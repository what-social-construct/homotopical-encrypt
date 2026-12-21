//! File-based Ed25519 operations on the exact message bytes supplied by the relay and validator runners.

use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use std::env;
use std::ffi::OsString;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::Path;
use std::process::ExitCode;
use tempfile::NamedTempFile;

mod round;

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

fn fixed<const N: usize>(path: &Path, length_error: &'static str) -> io::Result<[u8; N]> {
    let mut file = File::open(path)?;
    let mut bytes = [0; N];
    file.read_exact(&mut bytes)?;
    if file.read(&mut [0])? != 0 {
        return Err(invalid(length_error));
    }
    Ok(bytes)
}

// A same-directory NamedTempFile has mode 0600 on Unix. Publish only complete
// files and let persist_noclobber reject an existing destination atomically.
fn staged(path: &Path, data: &[u8]) -> io::Result<NamedTempFile> {
    let directory = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut file = NamedTempFile::new_in(directory)?;
    file.write_all(data)?;
    file.flush()?;
    Ok(file)
}

fn keygen(secret: &Path, public: &Path) -> io::Result<()> {
    let mut seed = [0; 32];
    File::open("/dev/urandom")?.read_exact(&mut seed)?;
    let key = SigningKey::from_bytes(&seed);
    let secret_file = staged(secret, &seed)?;
    let public_file = staged(public, key.verifying_key().as_bytes())?;
    secret_file.persist_noclobber(secret)?;
    if let Err(error) = public_file.persist_noclobber(public) {
        fs::remove_file(secret)?;
        return Err(error.error);
    }
    Ok(())
}

const VOTE_DOMAIN: &[u8] = b"HODGE_VOTE_TARGET_V1";

fn sign(secret: &Path, message: &Path, output: &Path) -> io::Result<()> {
    let key = SigningKey::from_bytes(&fixed(secret, "Expected a 32-byte secret seed.")?);
    let bytes = fs::read(message)?;
    if bytes.starts_with(VOTE_DOMAIN)
        || bytes.starts_with(round::DOMAIN)
        || bytes.starts_with(round::STATE_DOMAIN)
        || round::series::reserved(&bytes)
    {
        return Err(invalid("Vote targets require the journaled vote command."));
    }
    let signature = key.sign(&bytes);
    staged(output, &signature.to_bytes())?.persist_noclobber(output)?;
    Ok(())
}

// A cooperating validator uses one stable slot path per committee, validator,
// epoch, height, round and phase. Persist the *same bytes* we sign before
// releasing a vote. Atomic creation serializes concurrent proposals, including
// the retry after a crash between reserving a slot and emitting the signature.
fn vote(
    secret: &Path,
    public: &Path,
    message: &Path,
    slot: &Path,
    output: &Path,
) -> io::Result<()> {
    let key = SigningKey::from_bytes(&fixed(secret, "Expected a 32-byte secret seed.")?);
    if key.verifying_key().to_bytes() != fixed(public, "Expected registered validator key.")? {
        return Err(invalid("Wrong validator secret."));
    }
    let target = fs::read(message)?;
    if !target.starts_with(VOTE_DOMAIN) {
        return Err(invalid("Expected a canonical vote target."));
    }
    let pending = staged(slot, &target)?;
    pending.as_file().sync_all()?;
    match pending.persist_noclobber(slot) {
        Ok(_) => {}
        Err(err) if err.error.kind() == io::ErrorKind::AlreadyExists => {
            if fs::read(slot)? != target {
                return Err(invalid("Conflicting vote already recorded in this slot."));
            }
        }
        Err(err) => return Err(err.error),
    }
    let directory = slot
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    File::open(directory)?.sync_all()?;
    staged(output, &key.sign(&target).to_bytes())?.persist_noclobber(output)?;
    Ok(())
}

fn verify(public: &Path, message: &Path, signature: &Path) -> io::Result<()> {
    let bytes = fixed(public, "Expected a 32-byte public key.")?;
    let key =
        VerifyingKey::from_bytes(&bytes).map_err(|_| invalid("Invalid Ed25519 public key."))?;
    let signature = Signature::from_bytes(&fixed(signature, "Expected a 64-byte signature.")?);
    key.verify_strict(&fs::read(message)?, &signature)
        .map_err(|_| invalid("Ed25519 verification failed."))
}

fn run(args: &[OsString]) -> io::Result<()> {
    match args {
        [cmd, ..] if cmd.to_str().is_some_and(|name| name.starts_with("round-")) => round::run(args),
        [cmd, ..] if cmd.to_str().is_some_and(|name| name.starts_with("series-")) => round::series::run(args),
        [cmd, secret, public] if cmd == "keygen" => keygen(secret.as_ref(), public.as_ref()),
        [cmd, secret, message, output] if cmd == "sign" => sign(secret.as_ref(), message.as_ref(), output.as_ref()),
        [cmd, secret, public, message, slot, output] if cmd == "vote" =>
            vote(secret.as_ref(), public.as_ref(), message.as_ref(), slot.as_ref(), output.as_ref()),
        [cmd, public, message, signature] if cmd == "verify" => verify(public.as_ref(), message.as_ref(), signature.as_ref()),
        _ => Err(io::Error::new(io::ErrorKind::InvalidInput,
            "usage: hcp-relay-keys keygen NEW_SECRET NEW_PUBLIC | sign SECRET MESSAGE_FILE NEW_SIGNATURE | verify PUBLIC_FILE MESSAGE_FILE SIGNATURE_FILE | vote SECRET PUBLIC_FILE MESSAGE_FILE JOURNAL_SLOT NEW_SIGNATURE | round-init | round-vote | round-timeout | round-check | series-init | series-advance | series-vote | series-timeout | series-status | series-check")),
    }
}

fn main() -> ExitCode {
    match run(&env::args_os().skip(1).collect::<Vec<_>>()) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("hcp-relay-keys: {error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slot_survives_output_failure_and_rejects_conflicts() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let secret = dir.path().join("seed");
        let public = dir.path().join("public");
        let message = dir.path().join("message");
        let slot = dir.path().join("slot");
        let output = dir.path().join("vote");
        keygen(&secret, &public)?;
        fs::write(&message, b"HODGE_VOTE_TARGET_V1-first")?;
        assert!(sign(&secret, &message, &output).is_err());
        assert!(!output.exists());
        assert!(vote(&secret, &public, &message, &slot, &public).is_err());
        assert_eq!(fs::read(&slot)?, fs::read(&message)?);
        vote(&secret, &public, &message, &slot, &output)?;
        verify(&public, &message, &output)?;
        fs::write(&message, b"HODGE_VOTE_TARGET_V1-other")?;
        let other = dir.path().join("other");
        assert!(vote(&secret, &public, &message, &slot, &other).is_err());
        assert!(!other.exists());
        assert_eq!(fs::read(&slot)?, b"HODGE_VOTE_TARGET_V1-first");
        Ok(())
    }

    #[test]
    fn verifies_exact_message_with_registered_key() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let secret = dir.path().join("seed");
        let public = dir.path().join("public");
        let message = dir.path().join("advertisement");
        let signature = dir.path().join("signature");
        keygen(&secret, &public)?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(fs::metadata(&secret)?.permissions().mode() & 0o777, 0o600);
        }
        fs::write(&message, [0, 1, 0, 255])?;
        sign(&secret, &message, &signature)?;
        verify(&public, &message, &signature)?;

        let other = dir.path().join("other-public");
        keygen(&dir.path().join("other-seed"), &other)?;
        assert!(verify(&other, &message, &signature).is_err());
        fs::write(&message, [0, 1, 0, 254])?;
        assert!(verify(&public, &message, &signature).is_err());
        Ok(())
    }

    #[test]
    fn rejects_wrong_widths_and_existing_destinations() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let secret = dir.path().join("seed");
        let public = dir.path().join("public");
        let message = dir.path().join("message");
        let signature = dir.path().join("signature");
        keygen(&secret, &public)?;
        fs::write(&message, [])?;
        sign(&secret, &message, &signature)?;
        let original = fs::read(&signature)?;
        assert_eq!(original.len(), 64);
        assert!(sign(&secret, &message, &signature).is_err());
        assert_eq!(fs::read(&signature)?, original);

        let unused = dir.path().join("unused");
        let original_key = fs::read(&public)?;
        assert!(keygen(&unused, &public).is_err());
        assert!(!unused.exists());
        assert_eq!(fs::read(&public)?, original_key);
        assert!(keygen(&secret, &unused).is_err());
        assert!(!unused.exists());

        for width in [31, 33] {
            fs::write(&unused, vec![0; width])?;
            assert!(verify(&unused, &message, &signature).is_err());
            assert!(sign(&unused, &message, &dir.path().join("new-signature")).is_err());
        }
        for width in [63, 65] {
            fs::write(&unused, vec![0; width])?;
            assert!(verify(&public, &message, &unused).is_err());
        }
        Ok(())
    }
}
