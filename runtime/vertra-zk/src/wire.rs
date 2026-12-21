//! The bounded subset of the canonical Lean V2 encodings used by this prover.
use crate::circuit::{Digest, Witness};
use sha2::{Digest as _, Sha256};
use std::io::{Error, ErrorKind, Result};

const INSTANCE: &[u8] = b"HODGE_NATIVE_INSTANCE_V2";
const PATH_SIGNATURE: &[u8] = b"HOMOTOPICAL_ENCRYPT_PATH_SIGNATURE_V1";
const SIGNING_MESSAGE: &[u8] = b"HOMOTOPICAL_ENCRYPT_OWNER_INTENT_V1";

fn invalid(reason: &'static str) -> Error {
    Error::new(ErrorKind::InvalidData, reason)
}

struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn prefix(&mut self, prefix: &[u8]) -> Result<()> {
        self.0 = self
            .0
            .strip_prefix(prefix)
            .ok_or_else(|| invalid("unexpected wire domain or shape"))?;
        Ok(())
    }

    fn frame(&mut self) -> Result<Vec<u8>> {
        let mut value = Vec::new();
        loop {
            match self.0 {
                [0, rest @ ..] => {
                    self.0 = rest;
                    return Ok(value);
                }
                [1, byte, rest @ ..] => {
                    value.push(*byte);
                    self.0 = rest;
                }
                _ => return Err(invalid("invalid frame")),
            }
        }
    }

    fn fixed(&mut self) -> Result<Digest> {
        self.frame()?
            .try_into()
            .map_err(|_| invalid("expected a 32-byte value"))
    }

    fn ternary(&mut self) -> Result<i8> {
        let result = match self.0 {
            // Lean's natural digit list is empty for zero. Negative zero is noncanonical.
            [0, 0, rest @ ..] => (0, rest),
            [0, 1, 1, 0, rest @ ..] => (1, rest),
            [1, 1, 1, 0, rest @ ..] => (-1, rest),
            _ => return Err(invalid("expected a canonical signed value in [-1,1]")),
        };
        self.0 = result.1;
        Ok(result.0)
    }

    fn end(self) -> Result<()> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(invalid("trailing wire data"))
        }
    }
}

fn matrix(bytes: &[u8]) -> Result<i8> {
    let mut reader = Reader(bytes);
    reader.prefix(b"HODGE_COUPLING_V1")?;
    reader.prefix(&[1, 1, 0, 1, 1, 0])?; // rows = cols = 1
    let value = reader.ternary()?;
    reader.end()?;
    Ok(value)
}

pub fn witness(bytes: &[u8]) -> Result<Witness> {
    let mut outer = Reader(bytes);
    outer.prefix(b"HODGE_NATIVE_WITNESS_V2")?;
    let native_bytes = outer.frame()?;
    let nonce = outer.fixed()?;
    outer.end()?;

    let mut native = Reader(&native_bytes);
    native.prefix(b"HODGE_NATIVE_WITNESS_V1")?;
    let source = matrix(&native.frame()?)?;
    let target = matrix(&native.frame()?)?;
    let opening_bytes = native.frame()?;
    let salt = native.fixed()?;
    native.end()?;

    let mut opening = Reader(&opening_bytes);
    opening.prefix(b"HODGE_CIPHERTEXT_V1")?;
    // One row and column, then the column vector packet of three entries.
    opening.prefix(&[1, 1, 0, 1, 1, 0, 1, 3, 0, 1, 1, 0])?;
    let a = opening.ternary()?;
    let z = opening.ternary()?;
    let u = opening.ternary()?;
    opening.end()?;
    Ok(Witness {
        source,
        target,
        z,
        a,
        u,
        salt,
        nonce,
    })
}

pub struct Statement {
    pub names: [Digest; 3],
    pub signing_input_digest: Digest,
}

/// The ledger reconstructs these bytes from its registered owner and expected intent.
/// Hash the complete framing, including every byte of the signing message.
pub fn statement(bytes: &[u8]) -> Result<Statement> {
    let mut outer = Reader(bytes);
    outer.prefix(PATH_SIGNATURE)?;
    let key = outer.frame()?;
    // The application reconstructs the complete expected message. The
    // certified profile signs the anchored owner value across ballot rounds.
    if outer.0.starts_with(b"VERTRA_OWNER_VALUE_V2") {
        outer.prefix(b"VERTRA_OWNER_VALUE_V2")?;
        for _ in 0..3 {
            outer.fixed()?; // chain, parent history, ciphertext
        }
    } else {
        outer.prefix(SIGNING_MESSAGE)?;
        outer.prefix(b"HODGE_TRANSFER_PACKET_V1")?;
    }
    if outer.0.is_empty() {
        return Err(invalid("empty transfer signing body"));
    }

    let mut instance = Reader(&key);
    instance.prefix(INSTANCE)?;
    let names = [instance.fixed()?, instance.fixed()?, instance.fixed()?];
    instance.end()?;
    Ok(Statement {
        names,
        signing_input_digest: Sha256::digest(bytes).into(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trits_accept_exactly_the_canonical_encodings() {
        for (bytes, expected) in [(&[0, 0][..], 0), (&[0, 1, 1, 0], 1), (&[1, 1, 1, 0], -1)] {
            let mut reader = Reader(bytes);
            assert_eq!(reader.ternary().unwrap(), expected);
            reader.end().unwrap();
        }
        for invalid in [&[1, 0][..], &[0, 1, 0, 0], &[0, 1, 2, 0], &[1, 1, 1]] {
            assert!(Reader(invalid).ternary().is_err());
        }
    }
}
