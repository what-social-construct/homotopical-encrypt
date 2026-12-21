//! One-by-one native V2 profile over the BLS12-381 scalar field.
//! Each input coordinate is a trit. Signed arithmetic is performed before
//! selecting the SHA-256 digest of an exact, canonically encoded ciphertext.

use bellman::gadgets::boolean::{AllocatedBit, Boolean};
use bellman::gadgets::{multipack, sha256};
use bellman::{Circuit, ConstraintSystem, LinearCombination, SynthesisError};
use bls12_381::Scalar;
use sha2::{Digest as _, Sha256};

pub type Digest = [u8; 32];

#[derive(Clone)]
pub struct Witness {
    pub source: i8,
    pub target: i8,
    pub z: i8,
    pub a: i8,
    pub u: i8,
    pub salt: Digest,
    pub nonce: Digest,
}

pub struct TransferCircuit {
    pub witness: Option<Witness>,
    pub message_digest: Option<Digest>,
}

const CREDENTIAL_DOMAIN: &[u8] = b"HODGE_NATIVE_CREDENTIAL_V1";
const OPERATOR_DOMAIN: &[u8] = b"HODGE_OPERATOR_COMMITMENT_V1";
const MATRIX_DOMAIN: &[u8] = b"HODGE_COUPLING_V1";
const CIPHERTEXT_DOMAIN: &[u8] = b"HODGE_CIPHERTEXT_V1";
pub const AUTH_DOMAIN: &[u8] = b"VERTRA_NATIVE_AUTH_TAG_V1";

// Byte templates share the Lean framing between native hashing and circuit
// synthesis. A nonzero trit contributes a sign byte and a one-digit magnitude.
// Zero has an empty magnitude frame, so its preimage has a different length.
#[derive(Clone, Copy)]
enum Octet {
    Literal(u8),
    Sign,
    Salt(usize),
    Nonce(usize),
    Message(usize),
}

fn literals(bytes: &[u8]) -> Vec<Octet> {
    bytes.iter().copied().map(Octet::Literal).collect()
}

fn frame(input: impl IntoIterator<Item = Octet>) -> Vec<Octet> {
    let mut framed = Vec::new();
    for item in input {
        framed.extend([Octet::Literal(1), item]);
    }
    framed.push(Octet::Literal(0));
    framed
}

fn matrix(nonzero: bool) -> Vec<Octet> {
    let mut bytes = literals(MATRIX_DOMAIN);
    bytes.extend(literals(&[1, 1, 0, 1, 1, 0])); // two framed dimensions of 1
    if nonzero {
        bytes.push(Octet::Sign);
        bytes.extend(literals(&[1, 1, 0]));
    } else {
        bytes.extend(literals(&[0, 0]));
    }
    bytes
}

#[derive(Clone, Copy)]
enum HashKind {
    Credential,
    Operator,
    Authorization,
}

impl HashKind {
    fn template(self, nonzero: bool) -> Vec<Octet> {
        match self {
            Self::Credential => {
                let mut bytes = literals(CREDENTIAL_DOMAIN);
                bytes.extend(frame((0..32).map(Octet::Salt)));
                bytes.extend(matrix(nonzero));
                bytes
            }
            Self::Operator => {
                let mut bytes = literals(OPERATOR_DOMAIN);
                bytes.extend(frame(matrix(nonzero)));
                bytes.extend(frame((0..32).map(Octet::Nonce)));
                bytes
            }
            Self::Authorization => {
                let mut bytes = literals(AUTH_DOMAIN);
                bytes.extend((0..32).map(Octet::Salt));
                bytes.extend((0..32).map(Octet::Message));
                bytes
            }
        }
    }

    fn digest(self, signed: i8, witness: &Witness, message: &Digest) -> Digest {
        let bytes = self
            .template(signed != 0)
            .into_iter()
            .map(|octet| match octet {
                Octet::Literal(value) => value,
                Octet::Sign => u8::from(signed < 0),
                Octet::Salt(i) => witness.salt[i],
                Octet::Nonce(i) => witness.nonce[i],
                Octet::Message(i) => message[i],
            });
        Sha256::digest(bytes.collect::<Vec<_>>()).into()
    }
}

// CoupledCiphertext.encodeBody carries the native 1x1 dimensions followed
// by a 3x1 integer packet containing exact, information, and parity entries.
fn ciphertext_digest(a: i8, info: i8, parity: i8) -> Digest {
    let mut hash = Sha256::new();
    hash.update(CIPHERTEXT_DOMAIN);
    hash.update([1, 1, 0, 1, 1, 0, 1, 3, 0, 1, 1, 0]);
    for coordinate in [a, info, parity] {
        hash.update([u8::from(coordinate < 0)]);
        if coordinate != 0 {
            hash.update([1, coordinate.unsigned_abs()]);
        }
        hash.update([0]);
    }
    hash.finalize().into()
}

/// Public order is credential, operator commitment, ciphertext digest,
/// complete signing-message digest, and witness-dependent authorization tag.
pub fn public_digests(witness: &Witness, message: Digest) -> Option<[Digest; 5]> {
    let Witness {
        source,
        target,
        z,
        a,
        u,
        ..
    } = *witness;
    if [source, target, z, a, u]
        .iter()
        .any(|v| !(-1..=1).contains(v))
    {
        return None;
    }
    Some([
        HashKind::Credential.digest(source, witness, &message),
        HashKind::Operator.digest(target, witness, &message),
        ciphertext_digest(a, z - target * u, target * z + u),
        message,
        HashKind::Authorization.digest(0, witness, &message),
    ])
}

fn pack_digest(digest: &Digest) -> Vec<Scalar> {
    multipack::compute_multipacking(&multipack::bytes_to_bits(digest))
}

pub fn public_inputs(digests: &[Digest; 5]) -> Vec<Scalar> {
    digests.iter().flat_map(pack_digest).collect()
}

// Exactly one selector is set. The scalar expression therefore denotes a
// unique integer in [-bound, bound] (the largest bound in this profile is 2).
struct SignedWire {
    bound: i8,
    selectors: Vec<AllocatedBit>,
}

impl SignedWire {
    fn alloc<CS: ConstraintSystem<Scalar>>(
        mut cs: CS,
        bound: i8,
        value: Option<i8>,
    ) -> Result<Self, SynthesisError> {
        let selectors = (-bound..=bound)
            .map(|v| AllocatedBit::alloc(cs.namespace(|| format!("is {v}")), value.map(|x| x == v)))
            .collect::<Result<Vec<_>, _>>()?;
        cs.enforce(
            || "one hot",
            |lc| {
                selectors
                    .iter()
                    .fold(lc, |acc, bit| acc + bit.get_variable())
            },
            |lc| lc + CS::one(),
            |lc| lc + CS::one(),
        );
        Ok(Self { bound, selectors })
    }

    fn selector(&self, value: i8) -> Boolean {
        self.selectors[(self.bound + value) as usize].clone().into()
    }

    fn lc(&self) -> LinearCombination<Scalar> {
        (-self.bound..=self.bound).zip(&self.selectors).fold(
            LinearCombination::zero(),
            |lc, (value, bit)| {
                let magnitude = Scalar::from(value.unsigned_abs() as u64);
                let coefficient = if value < 0 { -magnitude } else { magnitude };
                lc + (coefficient, bit.get_variable())
            },
        )
    }
}

fn allocate_bytes<CS: ConstraintSystem<Scalar>>(
    mut cs: CS,
    value: Option<Digest>,
) -> Result<Vec<Boolean>, SynthesisError> {
    (0..256)
        .map(|bit| {
            let assignment = value.map(|bytes| bytes[bit / 8] & (1 << (7 - bit % 8)) != 0);
            AllocatedBit::alloc(cs.namespace(|| format!("bit {bit}")), assignment)
                .map(Boolean::from)
        })
        .collect()
}

struct BytesInCircuit {
    salt: Vec<Boolean>,
    nonce: Vec<Boolean>,
    message: Vec<Boolean>,
}

impl BytesInCircuit {
    fn hash<CS: ConstraintSystem<Scalar>>(
        &self,
        cs: CS,
        template: Vec<Octet>,
        negative: &Boolean,
    ) -> Result<Vec<Boolean>, SynthesisError> {
        let mut preimage = Vec::with_capacity(8 * template.len());
        for octet in template {
            match octet {
                Octet::Literal(b) => {
                    preimage.extend((0..8).rev().map(|k| Boolean::constant((b >> k) & 1 == 1)))
                }
                Octet::Sign => {
                    preimage.extend((0..7).map(|_| Boolean::constant(false)));
                    preimage.push(negative.clone());
                }
                Octet::Salt(i) => preimage.extend_from_slice(&self.salt[8 * i..8 * i + 8]),
                Octet::Nonce(i) => preimage.extend_from_slice(&self.nonce[8 * i..8 * i + 8]),
                Octet::Message(i) => preimage.extend_from_slice(&self.message[8 * i..8 * i + 8]),
            }
        }
        sha256::sha256(cs, &preimage)
    }

    fn matrix_hash<CS: ConstraintSystem<Scalar>>(
        &self,
        mut cs: CS,
        kind: HashKind,
        matrix: &SignedWire,
    ) -> Result<Vec<Boolean>, SynthesisError> {
        let negative = matrix.selector(-1);
        let zero = self.hash(
            cs.namespace(|| "hash zero encoding"),
            kind.template(false),
            &negative,
        )?;
        let nonzero = self.hash(
            cs.namespace(|| "hash one digit encoding"),
            kind.template(true),
            &negative,
        )?;
        let is_zero = matrix.selector(0);
        zero.iter()
            .zip(&nonzero)
            .enumerate()
            .map(|(i, (short, long))| {
                Boolean::sha256_ch(
                    cs.namespace(|| format!("select digest bit {i}")),
                    &is_zero,
                    short,
                    long,
                )
            })
            .collect()
    }
}

/// All possible coordinate triples fit in 75 rows. The lookup contains SHA-256
/// of each exact canonical preimage, including the short zero encoding. Its
/// selectors are constrained by the same signed wires as the native equations.
fn expose_ciphertext<CS: ConstraintSystem<Scalar>>(
    mut cs: CS,
    a: &SignedWire,
    info: &SignedWire,
    parity: &SignedWire,
) -> Result<(), SynthesisError> {
    let mut rows = Vec::new();
    for av in -1..=1 {
        for iv in -2..=2 {
            let prefix = Boolean::and(
                cs.namespace(|| format!("prefix {av} {iv}")),
                &a.selector(av),
                &info.selector(iv),
            )?;
            for pv in -2..=2 {
                let flag = Boolean::and(
                    cs.namespace(|| format!("row {av} {iv} {pv}")),
                    &prefix,
                    &parity.selector(pv),
                )?;
                rows.push((flag, pack_digest(&ciphertext_digest(av, iv, pv))));
            }
        }
    }
    for limb in 0..rows[0].1.len() {
        let input = cs.alloc_input(
            || format!("ciphertext limb {limb}"),
            || {
                for (flag, digest) in &rows {
                    if flag.get_value().ok_or(SynthesisError::AssignmentMissing)? {
                        return Ok(digest[limb]);
                    }
                }
                Err(SynthesisError::Unsatisfiable)
            },
        )?;
        cs.enforce(
            || format!("table lookup limb {limb}"),
            |lc| {
                rows.iter().fold(lc, |acc, (flag, digest)| {
                    acc + &flag.lc(CS::one(), digest[limb])
                })
            },
            |lc| lc + CS::one(),
            |lc| lc + input,
        );
    }
    Ok(())
}

impl Circuit<Scalar> for TransferCircuit {
    fn synthesize<CS: ConstraintSystem<Scalar>>(self, cs: &mut CS) -> Result<(), SynthesisError> {
        let w = self.witness.as_ref();
        if w.is_some_and(|w| {
            [w.source, w.target, w.z, w.a, w.u]
                .iter()
                .any(|v| !(-1..=1).contains(v))
        }) {
            return Err(SynthesisError::Unsatisfiable);
        }
        let source = SignedWire::alloc(cs.namespace(|| "source"), 1, w.map(|w| w.source))?;
        let target = SignedWire::alloc(cs.namespace(|| "target"), 1, w.map(|w| w.target))?;
        let z = SignedWire::alloc(cs.namespace(|| "message coordinate"), 1, w.map(|w| w.z))?;
        let a = SignedWire::alloc(cs.namespace(|| "exact opening"), 1, w.map(|w| w.a))?;
        let u = SignedWire::alloc(cs.namespace(|| "noise"), 1, w.map(|w| w.u))?;
        let info = SignedWire::alloc(
            cs.namespace(|| "information"),
            2,
            w.map(|w| w.z - w.target * w.u),
        )?;
        let parity = SignedWire::alloc(
            cs.namespace(|| "parity"),
            2,
            w.map(|w| w.target * w.z + w.u),
        )?;
        cs.enforce(
            || "integer information",
            |_| target.lc(),
            |_| u.lc(),
            |_| z.lc() - &info.lc(),
        );
        cs.enforce(
            || "integer parity",
            |_| target.lc(),
            |_| z.lc(),
            |_| parity.lc() - &u.lc(),
        );

        let bytes = BytesInCircuit {
            salt: allocate_bytes(cs.namespace(|| "credential salt"), w.map(|w| w.salt))?,
            nonce: allocate_bytes(cs.namespace(|| "operator nonce"), w.map(|w| w.nonce))?,
            message: allocate_bytes(
                cs.namespace(|| "complete message digest"),
                self.message_digest,
            )?,
        };
        let credential = bytes.matrix_hash(
            cs.namespace(|| "credential hash"),
            HashKind::Credential,
            &source,
        )?;
        let commitment = bytes.matrix_hash(
            cs.namespace(|| "operator hash"),
            HashKind::Operator,
            &target,
        )?;
        let tag = bytes.hash(
            cs.namespace(|| "authorization tag"),
            HashKind::Authorization.template(false),
            &Boolean::constant(false),
        )?;
        multipack::pack_into_inputs(cs.namespace(|| "public credential"), &credential)?;
        multipack::pack_into_inputs(cs.namespace(|| "public operator commitment"), &commitment)?;
        expose_ciphertext(cs.namespace(|| "public ciphertext"), &a, &info, &parity)?;
        multipack::pack_into_inputs(cs.namespace(|| "public message"), &bytes.message)?;
        multipack::pack_into_inputs(cs.namespace(|| "public authorization tag"), &tag)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bellman::gadgets::test::TestConstraintSystem;

    #[test]
    fn hashes_and_signed_arithmetic_agree_at_the_profile_boundaries() {
        let mut shape = None;
        let message = std::array::from_fn(|i| (5 * i) as u8);
        for (source, target, z, a, u) in [(0, -1, 1, 0, -1), (-1, 0, -1, 1, 1), (1, 1, 1, -1, -1)] {
            let witness = Witness {
                source,
                target,
                z,
                a,
                u,
                salt: std::array::from_fn(|i| (3 * i + 1) as u8),
                nonce: std::array::from_fn(|i| (255 - i) as u8),
            };
            let names = public_digests(&witness, message).unwrap();
            let mut cs = TestConstraintSystem::new();
            TransferCircuit {
                witness: Some(witness),
                message_digest: Some(message),
            }
            .synthesize(&mut cs)
            .unwrap();
            assert!(cs.is_satisfied(), "{:?}", cs.which_is_unsatisfied());
            assert!(cs.verify(&public_inputs(&names)));
            if let Some(previous) = shape.replace(cs.num_constraints()) {
                assert_eq!(previous, cs.num_constraints());
            }
            for i in 0..names.len() {
                let mut changed = names;
                changed[i][0] ^= 1;
                assert!(!cs.verify(&public_inputs(&changed)), "digest {i}");
            }
            // Two one-hot settings can still be well-formed integers. Alter both
            // selectors, retaining the other wires, to exercise the actual equation.
            let info = z - target * u;
            let other_info = if info == 0 { 1 } else { 0 };
            cs.set(&format!("information/is {info}/boolean"), Scalar::zero());
            cs.set(
                &format!("information/is {other_info}/boolean"),
                Scalar::one(),
            );
            assert_eq!(cs.which_is_unsatisfied(), Some("integer information"));
        }
        eprintln!("bounded V2 constraints: {}", shape.unwrap());
    }
}
