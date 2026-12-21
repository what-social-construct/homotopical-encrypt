mod circuit;
mod wire;

use bellman::groth16::{
    create_random_proof, generate_random_parameters, prepare_verifying_key, verify_proof,
    Parameters, Proof, VerifyingKey,
};
use bls12_381::Bls12;
use circuit::{public_digests, public_inputs, TransferCircuit};
use rand_core::OsRng;
use std::error::Error;
use std::ffi::OsString;
use std::fs::File;
use std::io::{BufReader, BufWriter, Cursor, Read, Write};
use std::path::Path;

type Result<T> = std::result::Result<T, Box<dyn Error>>;
const PROOF_DOMAIN: &[u8] = b"VERTRA_NATIVE_OWNER_GROTH16_BLS12_381_V1";
const PUBLIC_LIMIT: u64 = 1024 * 1024;

fn parent(path: &Path) -> &Path {
    path.parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."))
}

fn read_small(path: &Path, max: u64) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    File::open(path)?.take(max + 1).read_to_end(&mut bytes)?;
    if bytes.len() as u64 > max {
        return Err("file exceeds bounded profile limit".into());
    }
    Ok(bytes)
}

fn require_end(reader: &mut impl Read) -> Result<()> {
    if reader.read(&mut [0])? != 0 {
        return Err("trailing bytes".into());
    }
    Ok(())
}

fn setup(destination: &Path) -> Result<()> {
    if destination.try_exists()? {
        return Err("setup destination already exists".into());
    }
    let staging = tempfile::tempdir_in(parent(destination))?;
    let circuit = TransferCircuit {
        witness: None,
        message_digest: None,
    };
    let params = generate_random_parameters::<Bls12, _, _>(circuit, &mut OsRng)?;
    let mut data = BufWriter::new(File::create(staging.path().join("params.bin"))?);
    params.write(&mut data)?;
    data.flush()?;
    data.get_ref().sync_all()?;
    let mut vk = File::create(staging.path().join("vk.bin"))?;
    params.vk.write(&mut vk)?;
    vk.sync_all()?;
    drop(data);
    drop(vk);
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        use rustix::fs::{renameat_with, RenameFlags, CWD};
        renameat_with(
            CWD,
            staging.path(),
            CWD,
            destination,
            RenameFlags::NOREPLACE,
        )?;
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    std::fs::rename(staging.path(), destination)?;
    let _ = staging.keep();
    println!("Created bounded development setup");
    Ok(())
}

fn prove(params_path: &Path, witness_path: &Path, public_path: &Path, output: &Path) -> Result<()> {
    if output.try_exists()? {
        return Err("proof destination already exists".into());
    }
    let witness = wire::witness(&read_small(witness_path, 4096)?)?;
    let statement = wire::statement(&read_small(public_path, PUBLIC_LIMIT)?)?;
    let digests = public_digests(&witness, statement.signing_input_digest)
        .ok_or("private inputs exceed the bounded circuit profile")?;
    if digests[..3] != statement.names {
        return Err("private witness does not open the registered public instance".into());
    }
    let mut reader = BufReader::new(File::open(params_path)?);
    let params = Parameters::<Bls12>::read(&mut reader, true)?;
    require_end(&mut reader)?;
    let circuit = TransferCircuit {
        witness: Some(witness),
        message_digest: Some(statement.signing_input_digest),
    };
    let proof = create_random_proof(circuit, &params, &mut OsRng)?;
    verify_proof(
        &prepare_verifying_key(&params.vk),
        &proof,
        &public_inputs(&digests),
    )?;
    let mut file = tempfile::NamedTempFile::new_in(parent(output))?;
    file.write_all(PROOF_DOMAIN)?;
    file.write_all(&digests[4])?;
    proof.write(&mut file)?;
    file.as_file().sync_all()?;
    file.persist_noclobber(output)?;
    println!("Created bounded transfer proof");
    Ok(())
}

fn verify(vk_path: &Path, public_path: &Path, proof_path: &Path) -> Result<()> {
    let statement = wire::statement(&read_small(public_path, PUBLIC_LIMIT)?)?;
    let bytes = read_small(proof_path, (PROOF_DOMAIN.len() + 32 + 192) as u64)?;
    let body = bytes
        .strip_prefix(PROOF_DOMAIN)
        .ok_or("wrong proof profile")?;
    let mut reader = Cursor::new(body);
    let mut tag = [0; 32];
    reader.read_exact(&mut tag)?;
    let proof = Proof::<Bls12>::read(&mut reader)?;
    require_end(&mut reader)?;

    let mut key_reader = Cursor::new(read_small(vk_path, 8192)?);
    let key = VerifyingKey::<Bls12>::read(&mut key_reader)?;
    require_end(&mut key_reader)?;
    let [credential, operator, ciphertext] = statement.names;
    let digests = [
        credential,
        operator,
        ciphertext,
        statement.signing_input_digest,
        tag,
    ];
    verify_proof(
        &prepare_verifying_key(&key),
        &proof,
        &public_inputs(&digests),
    )?;
    println!("Verified bounded transfer proof");
    Ok(())
}

fn run(args: &[OsString]) -> Result<()> {
    match args {
        [cmd, dir] if cmd == "setup" => setup(dir.as_ref()),
        [cmd, params, witness, public, proof] if cmd == "prove" => {
            prove(params.as_ref(), witness.as_ref(), public.as_ref(), proof.as_ref())
        }
        [cmd, vk, public, proof] if cmd == "verify" => {
            verify(vk.as_ref(), public.as_ref(), proof.as_ref())
        }
        _ => Err("usage: vertra-zk setup NEW_DIR | prove PARAMS WITNESS PUBLIC NEW_PROOF | verify TRUSTED_VK EXPECTED_PUBLIC PROOF".into()),
    }
}

fn main() {
    if let Err(error) = run(&std::env::args_os().skip(1).collect::<Vec<_>>()) {
        eprintln!("vertra-zk: {error}");
        std::process::exit(1);
    }
}
