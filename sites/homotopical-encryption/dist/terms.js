const sections = "https://github.com/what-social-construct/homotopical-encrypt/blob/main/papers/paper1/sections/";
const hansenGhrist = "https://arxiv.org/abs/1808.01513";

export const terms = {
  sheaf: {
    title: "Cellular sheaf",
    body: "Each cell has a space of possible values, called its stalk. Linear maps carry values from a face to a cell containing it, and following two successive maps gives the same result as going directly.",
    source: hansenGhrist,
  },
  cochain: {
    title: "Cochain",
    body: "A cochain chooses one value in the stalk of each cell of a given dimension. A 0-cochain assigns values to vertices, and a 1-cochain assigns values to edges. The ciphertext here is a 1-cochain.",
    source: sections + "02-primitives.tex",
  },
  isomorphism: {
    title: "Cochain isomorphism",
    body: "A reversible map in each degree translates between two cochain complexes. Translating and then taking the coboundary gives the same result as taking the coboundary and then translating.",
    source: sections + "03-coupled-encryption.tex",
  },
  homotopy: {
    title: "Public homotopy class",
    body: "At fixed dimensions, all presentations in this family have isomorphic cochain complexes and agree on the public cohomology tests. One public class describes them all, even when their harmonic lattices sit in different places in the ciphertext coordinates.",
    source: sections + "03-coupled-encryption.tex",
  },
  witness: {
    title: "Private witness",
    body: "The witness specifies which presentation generated this instance. That choice fixes the operator that extracts the harmonic component of the ciphertext.",
    source: sections + "02-harmonic-cochain-problem.tex",
  },
  hodge: {
    title: "Hodge operator",
    body: "Here the Hodge operator is the degree-one Laplacian Δ, built from the coboundary maps and the presentation’s inner products. Its zero space consists of the harmonic cochains. Projecting the ciphertext onto that space extracts its harmonic component.",
    source: sections + "02-primitives.tex",
  },
  lattice: {
    title: "Harmonic lattice",
    body: "Take the harmonic space of the chosen operator and keep the cochains with integer coordinates. In this family those points form a lattice, and the encoding places the message at one of them.",
    source: sections + "03-coupled-encryption.tex",
  },
  ideal: {
    title: "Ideal solver",
    body: "Imagine a function that always returns a correct closest point for the lattice basis and target you give it, however long an actual computation might take. In the comparison, both decoders have access to the same function.",
    source: sections + "03-cvp-comparison.tex",
  },
  cvp: {
    title: "Closest vector problem (CVP)",
    body: "Given a lattice basis and a target point, find a lattice point at the smallest Euclidean distance from the target. If several points tie, any one of them answers the problem.",
    source: sections + "03-cvp-comparison.tex",
  },
  hcp: {
    title: "Harmonic Cochain Problem (HCP)",
    body: "Given a ciphertext cochain and its public class, recover the harmonic component selected by the generating presentation. Different private witnesses compatible with the same public observation can select different cochains.",
    source: sections + "02-harmonic-cochain-problem.tex",
  },
  commitment: {
    title: "Operator commitment",
    body: "The published digest binds the encoding of the coupling matrix to a fresh private 256-bit nonce. Someone who later receives both can check that they produce the published digest.",
    source: sections + "operator-commitment.tex",
  },
  oracle: {
    title: "Byte random oracle",
    body: "In the experiment, a fresh byte-string input gets a uniformly random 32-byte reply. Repeating the same input returns the same reply, and the decoder can use earlier replies to choose its next query.",
    source: sections + "operator-random-oracle.tex",
  },
};

export const primer = {
  title: "How two vertices compare notes",
  body: "Jakob Hansen and Robert Ghrist show how the familiar graph Laplacian extends to cellular sheaves. Start with a single edge. Its two vertices may hold different kinds of data, so each endpoint has a map into the edge’s space. There the two values can be compared.",
  example: "Let both maps copy a number unchanged. Put 2 at the tail and 5 at the head of the edge. These vertex values form a 0-cochain. Its coboundary puts 5 − 2 = 3 on the edge. If both values were 2, the difference would be zero and the assignments would agree there.",
  sourceTitle: "Hansen & Ghrist · Toward a Spectral Theory of Cellular Sheaves",
  url: hansenGhrist,
};
