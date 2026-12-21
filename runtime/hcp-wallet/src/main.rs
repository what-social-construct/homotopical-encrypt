//! Paper 1's direct fresh-sign profile with A = I, d = 1, and a = 0.
use std::env;
use std::fs::{self, DirBuilder, File, OpenOptions};
use std::io::{self, Read, Write};
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::path::Path;

const DOMAIN: &[u8] = b"HODGE_CIPHERTEXT_V1";
const ZERO: [u8; 2] = [0, 0];
const POS_TWO: [u8; 4] = [0, 1, 2, 0];
const NEG_TWO: [u8; 4] = [1, 1, 2, 0];

fn invalid(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

fn read_bits(path: &Path) -> io::Result<Vec<u8>> {
    let mut bits = fs::read(path)?;
    if bits.last() == Some(&b'\n') {
        bits.pop();
        if bits.last() == Some(&b'\r') {
            bits.pop();
        }
    }
    if bits.is_empty() || !bits.iter().all(|bit| matches!(bit, b'0' | b'1')) {
        return Err(invalid("expected a nonempty line of 0 and 1 bits"));
    }
    Ok(bits)
}

// CoupledCodec.encodeNat tags each little-endian magnitude byte and terminates with 0.
fn push_nat(bytes: &mut Vec<u8>, mut n: usize) {
    while n != 0 {
        bytes.extend_from_slice(&[1, n as u8]);
        n >>= 8;
    }
    bytes.push(0);
}

fn header(width: usize) -> io::Result<Vec<u8>> {
    if width == 0 {
        return Err(invalid(
            "the direct fresh-sign profile requires a positive width",
        ));
    }
    let coordinates = width
        .checked_mul(2)
        .and_then(|n| n.checked_add(1))
        .ok_or_else(|| invalid("message width exceeds the supported address space"))?;
    let mut bytes = DOMAIN.to_vec();
    // Public rows, columns, and the shape of the column of observed edge values.
    for n in [width, width, coordinates, 1] {
        push_nat(&mut bytes, n);
    }
    Ok(bytes)
}

fn encode(key: &[u8], message: &[u8]) -> io::Result<Vec<u8>> {
    if key.len() != message.len() {
        return Err(invalid("key and message widths differ"));
    }
    let mut bytes = header(key.len())?;
    for _ in 0..=key.len() {
        bytes.extend_from_slice(&ZERO); // Exact coordinate and all information coordinates.
    }
    for (k, m) in key.iter().zip(message) {
        bytes.extend_from_slice(if k == m { &POS_TWO } else { &NEG_TWO });
    }
    Ok(bytes)
}

fn checked_parity(width: usize, ciphertext: &[u8]) -> io::Result<std::slice::ChunksExact<'_, u8>> {
    let header = header(width)?;
    let body = ciphertext.strip_prefix(header.as_slice()).ok_or_else(|| {
        invalid("ciphertext does not match the canonical profile for the expected width")
    })?;
    // Each bit contributes a zero information coordinate and a signed parity.
    // Check the length before splitting so an untrusted width cannot drive allocation.
    let body_len = width
        .checked_mul(ZERO.len() + POS_TWO.len())
        .and_then(|len| len.checked_add(ZERO.len()));
    if body_len != Some(body.len()) {
        return Err(invalid("wrong number or size of ciphertext coordinates"));
    }
    let (zeros, parity) = body.split_at((width + 1) * ZERO.len());
    if zeros.iter().any(|&byte| byte != 0) {
        return Err(invalid(
            "expected canonical zero exact and information coordinates",
        ));
    }
    let terms = parity.chunks_exact(POS_TWO.len());
    if terms.clone().any(|term| term != POS_TWO && term != NEG_TWO) {
        return Err(invalid(
            "expected a canonical parity coordinate of +2 or -2",
        ));
    }
    Ok(terms)
}

fn recover(key: &[u8], ciphertext: &[u8]) -> io::Result<Vec<u8>> {
    let parity = checked_parity(key.len(), ciphertext)?;
    Ok(key
        .iter()
        .zip(parity)
        .map(|(&bit, term)| if term == POS_TWO { bit } else { bit ^ 1 })
        .collect())
}

fn create_file(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)?;
    file.write_all(bytes)?;
    file.sync_all()
}

fn seal(message_file: &Path, directory: &Path) -> io::Result<()> {
    let message = read_bits(message_file)?;
    let mut key = vec![0; message.len()];
    File::open("/dev/urandom")?.read_exact(&mut key)?;
    for bit in &mut key {
        *bit = b'0' + (*bit & 1);
    }
    let ciphertext = encode(&key, &message)?;
    DirBuilder::new().mode(0o700).create(directory)?;
    let key_file = directory.join("key.bits");
    let pending = directory.join("ciphertext.tmp");
    // Only expose the final ciphertext name once the complete private key is on disk.
    let result = (|| {
        create_file(&key_file, &key)?;
        create_file(&pending, &ciphertext)?;
        fs::rename(&pending, directory.join("ciphertext.hcp"))
    })();
    if result.is_err() {
        let _ = fs::remove_file(&pending);
        let _ = fs::remove_file(&key_file);
        let _ = fs::remove_dir(directory);
    }
    result
}

fn run() -> io::Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    match args.as_slice() {
        [cmd, message, directory] if cmd == "seal" => seal(message.as_ref(), directory.as_ref()),
        [cmd, width, ciphertext] if cmd == "check" => {
            let width = width.to_str().and_then(|s| s.parse::<usize>().ok())
                .ok_or_else(|| invalid("expected a positive integer width"))?;
            checked_parity(width, &fs::read(ciphertext)?).map(drop)
        }
        [cmd, key, ciphertext] if cmd == "open" => {
            let bits = recover(&read_bits(key.as_ref())?, &fs::read(ciphertext)?)?;
            let mut out = io::stdout().lock();
            out.write_all(&bits)?;
            out.write_all(b"\n")
        }
        _ => Err(invalid(
            "usage: hcp-wallet seal BITS_FILE NEW_PRIVATE_DIR | check WIDTH CIPHERTEXT_FILE | open KEY_FILE CIPHERTEXT_FILE",
        )),
    }
}

fn main() {
    if let Err(error) = run() {
        eprintln!("hcp-wallet: {error}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn agreement_has_positive_parity_and_recovery_reverses_it() {
        for key in [b"00", b"01", b"10", b"11"] {
            for message in [b"00", b"01", b"10", b"11"] {
                let bytes = encode(key, message).unwrap();
                let terms = checked_parity(2, &bytes).unwrap();
                for ((k, m), t) in key.iter().zip(message).zip(terms) {
                    assert_eq!(t, if k == m { POS_TWO } else { NEG_TWO });
                }
                assert_eq!(recover(key, &bytes).unwrap(), message);
            }
        }
    }

    #[test]
    fn multi_byte_width_and_canonical_rejection() {
        let key = vec![b'0'; 256];
        let message = vec![b'1'; 256];
        let bytes = encode(&key, &message).unwrap();
        assert_eq!(&bytes[DOMAIN.len()..][..5], &[1, 0, 1, 1, 0]);
        assert_eq!(recover(&key, &bytes).unwrap(), message);
        for i in [
            0,
            DOMAIN.len(),
            header(256).unwrap().len() + 2 * (256 + 1) - 1,
            bytes.len() - 1,
        ] {
            let mut changed = bytes.clone();
            changed[i] = 254;
            assert!(recover(&key, &changed).is_err());
        }
        assert!(recover(&key[..255], &bytes).is_err());
        assert!(recover(&key, &bytes[..bytes.len() - 1]).is_err());
        let mut trailing = bytes;
        trailing.push(0);
        assert!(recover(&key, &trailing).is_err());
    }

    #[test]
    fn public_check_enforces_the_unit_profile_on_canonical_cochains() {
        // These are valid generic cochains at width one. Only the last two
        // belong to the image of the direct fresh-sign sampler.
        for (information, parity, accepted) in [
            (ZERO.as_slice(), ZERO.as_slice(), false),
            (POS_TWO.as_slice(), ZERO.as_slice(), false),
            (ZERO.as_slice(), POS_TWO.as_slice(), true),
            (ZERO.as_slice(), NEG_TWO.as_slice(), true),
        ] {
            let mut ciphertext = header(1).unwrap();
            ciphertext.extend_from_slice(&ZERO);
            ciphertext.extend_from_slice(information);
            ciphertext.extend_from_slice(parity);
            assert_eq!(checked_parity(1, &ciphertext).is_ok(), accepted);
            assert_eq!(recover(b"0", &ciphertext).is_ok(), accepted);
            assert!(checked_parity(2, &ciphertext).is_err());
        }
        assert!(checked_parity(0, &[]).is_err());
        assert!(checked_parity(usize::MAX, &[]).is_err());
    }
}
