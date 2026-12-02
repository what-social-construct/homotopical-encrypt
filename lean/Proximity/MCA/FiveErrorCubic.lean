module

public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! # The residual two-site locator on a fixed three-site chart -/

set_option autoImplicit false

namespace ProximityCoding.MCA.FiveErrorCubic

open Matrix Polynomial
open scoped BigOperators Matrix

variable {F : Type*} [Field F]

/-- Only moments zero through four enter the anchored matrix. -/
def hankel (m : ℕ → F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of fun i j => m (i.val + j.val)

/-- Pair a syndrome functional with multiples of the anchor locator. -/
noncomputable def moment (w : F[X] →ₗ[F] F) (g : F[X]) (i : ℕ) : F :=
  w (g * X ^ i)

/-- Coefficients in increasing degree of the remaining locator `(X-a)(X-b)`. -/
def locator (a b : F) : Fin 3 → F := ![a*b, -(a+b), 1]

/-- The three rows applied to a split residual locator are the three translated
checks for the full support. They use polynomials of degree at most seven when
the fixed locator `g` has degree three. -/
theorem hankel_mulVec_locator (w : F[X] →ₗ[F] F) (g : F[X]) (a b : F) (i : Fin 3) :
    (hankel (moment w g) *ᵥ locator a b) i =
      w (g * X ^ i.val * ((X - C a) * (X - C b))) := by
  have expansion : g * X ^ i.val * ((X - C a) * (X - C b)) =
      (a*b) • (g * X ^ (i.val + 0)) +
      (-(a+b)) • (g * X ^ (i.val + 1)) + g * X ^ (i.val + 2) := by
    simp only [smul_eq_C_mul, map_neg, map_add, map_mul, pow_add, pow_zero, pow_one]
    ring
  rw [expansion, map_add, map_add, map_smul, map_smul]
  simp [hankel, moment, Matrix.mulVec, dotProduct, Fin.sum_univ_three, locator]
  ring

/-- Cubic in the challenge for the moment pencil `s + γ t`. -/
noncomputable def challengePolynomial (s t : ℕ → F) : F[X] :=
  ((X : F[X]) • (hankel t).map C + (hankel s).map C).det

theorem challengePolynomial_natDegree_le (s t : ℕ → F) :
    (challengePolynomial s t).natDegree ≤ 3 := by
  exact (natDegree_det_X_add_C_le (hankel t) (hankel s)).trans (by decide)

theorem challengePolynomial_eval (s t : ℕ → F) (γ : F) :
    (challengePolynomial s t).eval γ = (hankel fun i => s i + γ * t i).det := by
  unfold challengePolynomial
  change (evalRingHom γ) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hankel, add_comm]
  exact mul_comm _ _

/-- Every challenge passing the three anchored locator checks is a root.
The residual locator is monic and hence gives a nonzero kernel vector. -/
theorem isRoot_of_checks (s t : F[X] →ₗ[F] F) (g : F[X]) (a b γ : F)
    (checks : ∀ i : Fin 3, (s + γ • t) (g * X ^ i.val * ((X-C a)*(X-C b))) = 0) :
    (challengePolynomial (moment s g) (moment t g)).IsRoot γ := by
  rw [IsRoot.def, challengePolynomial_eval]
  have moments : (fun i => moment s g i + γ * moment t g i) = moment (s + γ • t) g := rfl
  rw [moments]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨locator a b, ?_, funext fun i => (hankel_mulVec_locator _ _ _ _ _).trans (checks i)⟩
  intro zero
  have := congrFun zero (2 : Fin 3)
  simp [locator] at this

/-- A nonzero challenge polynomial admits at most three distinct roots,
including roots of checks coming from different residual site pairs. -/
theorem roots_card_le_three (s t : ℕ → F) (nonzero : challengePolynomial s t ≠ 0)
    (marks : Finset F) (roots : ∀ γ ∈ marks, (challengePolynomial s t).IsRoot γ) :
    marks.card ≤ 3 := by
  classical
  have sub : marks ⊆ (challengePolynomial s t).roots.toFinset := fun γ h =>
    Multiset.mem_toFinset.mpr ((mem_roots nonzero).mpr (roots γ h))
  exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (challengePolynomial_natDegree_le _ _)))

/-- Moments on the plane spanned by three projected site columns. -/
def planeMoments (x weight : Fin 3 → F) (i : ℕ) : F := ∑ j, weight j * x j ^ i

/-- On the site plane the matrix is a Vandermonde Gram product. -/
theorem hankel_plane (x weight : Fin 3 → F) :
    hankel (planeMoments x weight) = (vandermonde x).transpose * diagonal weight * vandermonde x := by
  ext i j
  change _ = ∑ k, ((vandermonde x).transpose * diagonal weight) i k * vandermonde x k j
  simp only [hankel, Matrix.of_apply, planeMoments, Matrix.mul_diagonal,
    Matrix.transpose_apply, Matrix.vandermonde, pow_add]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The cubic cuts the three secant sides of a plane on distinct sites.
The Vandermonde coefficient records precisely when the sites collide. -/
theorem det_hankel_plane (x weight : Fin 3 → F) :
    (hankel (planeMoments x weight)).det =
      ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1))^2 * (weight 0 * weight 1 * weight 2) := by
  have vand : (vandermonde x).det = (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1) := by
    rw [Matrix.det_fin_three]
    simp [Matrix.vandermonde]
    ring
  rw [hankel_plane, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, vand]
  simp only [Fin.prod_univ_three]
  ring

/-- Odd moments on the singular challenge line, with entries
`(0,1,0,γ,0)` through degree four. -/
def oddMoments (γ : F) (i : ℕ) : F :=
  if i = 1 then 1 else if i = 3 then γ else 0

/-- On the identically singular pencil, the residual kernel records
the single monic quadratic `X²−γ` for every challenge. -/
theorem oddMoments_kernel (γ : F) (v : Fin 3 → F) :
    hankel (oddMoments γ) *ᵥ v = 0 ↔ v 1 = 0 ∧ v 0 = -γ * v 2 := by
  have row (i : Fin 3) : (hankel (oddMoments γ) *ᵥ v) i =
      oddMoments γ i.val * v 0 + oddMoments γ (i.val+1) * v 1 +
        oddMoments γ (i.val+2) * v 2 := by
    simp [hankel, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
  constructor
  · intro zero
    have first := congrFun zero (0 : Fin 3)
    have second := congrFun zero (1 : Fin 3)
    rw [row] at first second
    simp [oddMoments] at first second
    exact ⟨first, by simpa only [neg_mul] using eq_neg_of_add_eq_zero_left second⟩
  · rintro ⟨one, start⟩
    funext i
    rw [row]
    fin_cases i <;> simp [oddMoments, one, start]

theorem det_oddMoments (γ : F) : (hankel (oddMoments γ)).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨![-γ, 0, 1], ?_, (oddMoments_kernel _ _).mpr (by simp)⟩
  intro zero
  have := congrFun zero (2 : Fin 3)
  simp at this

end ProximityCoding.MCA.FiveErrorCubic
