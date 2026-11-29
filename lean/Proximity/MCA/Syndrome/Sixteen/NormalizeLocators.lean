module

public import Proximity.MCA.Syndrome.Sixteen.NormalizeSupports
public import Proximity.MCA.Syndrome.Sixteen.ThresholdField

@[expose] public section

/-! # Transport of the cubic locator test under a cyclic shift -/

set_option autoImplicit false

namespace ProximityCoding.MCA.Syndrome.Sixteen

open LocatorCensus Polynomial

private theorem site_unrotate (shift i : Fin 16) :
    site shift * site (rotate shift i) = site i := by
  change site shift * site (i - shift) = site i
  have checked : ∀ s j : Fin 16, site s * site (j - s) = site j := by decide
  exact checked shift i

private noncomputable def rescale (shift : Fin 16) : RSField :=
  algebraMap BaseField RSField (site shift)

private theorem rescale_ne_zero (shift : Fin 16) : rescale shift ≠ 0 := by
  apply (map_ne_zero_iff _ (algebraMap BaseField RSField).injective).mpr
  exact pow_ne_zero _ (by decide : root ≠ 0)

/-- Undoing the rotation scales the three elementary symmetric coefficients
of a monic cubic by the first three powers of the same root. -/
private theorem locator_eq_rescaled_coefficients {shift : Fin 16} {E : Finset (Fin 16)}
    {t : Triple} (ht : ordered t) (rep : support t = E.image (rotate shift)) :
    parameters.capacityVanishingPolynomial E =
      X ^ 3 + C (rescale shift * algebraMap BaseField RSField (coefficients t).1) * X ^ 2 +
      C (rescale shift ^ 2 * algebraMap BaseField RSField (coefficients t).2.1) * X +
      C (rescale shift ^ 3 * algebraMap BaseField RSField (coefficients t).2.2) := by
  classical
  have point (i : Fin 16) : parameters.domain.point i =
      rescale shift * algebraMap BaseField RSField (site (rotate shift i)) := by
    change algebraMap BaseField RSField (site i) = _
    rw [rescale, ← map_mul, site_unrotate]
  have firstDistinct : t.1 ∉ ({t.2.1, t.2.2} : Finset _) := by
    simp [ne_of_lt ht.1, ne_of_lt (ht.1.trans ht.2)]
  rw [ReedSolomon.Parameters.capacityVanishingPolynomial]
  simp_rw [point]
  rw [← Finset.prod_image (f := fun i => X - C
    (rescale shift * algebraMap BaseField RSField (site i))) (rotate_injective shift).injOn,
    ← rep, LocatorCensus.support,
    Finset.prod_insert firstDistinct, Finset.prod_pair (ne_of_lt ht.2)]
  simp only [coefficients, map_neg, map_add, map_mul, map_pow]
  ring

private def coordinates (v : Coefficients) : Fin 3 → BaseField := ![v.1, v.2.1, v.2.2]

private theorem coordinates_injective : Function.Injective coordinates := by
  intro u v equal
  exact Prod.ext (congrFun equal 0) (Prod.ext (congrFun equal 1) (congrFun equal 2))

private theorem coordinates_sub (u v : Coefficients) (j : Fin 3) :
    coordinates (u - v) j = coordinates u j - coordinates v j := by
  fin_cases j <;> rfl

private theorem coordinates_scale (s : BaseField) (v : Coefficients) (j : Fin 3) :
    coordinates (scale s v) j = s * coordinates v j := by
  fin_cases j <;> rfl

private theorem normalize_eq_of_proportional (u v : Coefficients) (s : RSField) (hs : s ≠ 0)
    (proportional : ∀ j, algebraMap BaseField RSField (coordinates u j) =
      s * algebraMap BaseField RSField (coordinates v j)) : normalize u = normalize v := by
  by_cases someNonzero : ∃ j, coordinates v j ≠ 0
  · obtain ⟨j, hj⟩ := someNonzero
    have hu : coordinates u j ≠ 0 := by
      intro zero
      have hs' := proportional j
      rw [zero, map_zero] at hs'
      exact (mul_ne_zero hs
        ((map_ne_zero_iff _ (algebraMap BaseField RSField).injective).mpr hj)) hs'.symm
    have eqScale : u = scale (coordinates u j / coordinates v j) v := by
      apply coordinates_injective
      funext i
      rw [coordinates_scale]
      exact direction_descends (coordinates u) (coordinates v) j hj s proportional i
    rw [eqScale, normalize_scale _ _ (div_ne_zero hu hj)]
  · apply congrArg normalize
    apply coordinates_injective
    funext i
    have hv : coordinates v i = 0 := by
      by_contra h
      exact someNonzero ⟨i, h⟩
    apply (algebraMap BaseField RSField).injective
    simpa only [hv, map_zero, mul_zero] using proportional i

private theorem locator_coefficient {shift : Fin 16} {E : Finset (Fin 16)} {t : Triple}
    (ht : ordered t) (rep : support t = E.image (rotate shift)) (j : Fin 3) :
    (parameters.capacityVanishingPolynomial E).coeff (2 - j.val) =
      rescale shift ^ (j.val + 1) * algebraMap BaseField RSField (coordinates (coefficients t) j) := by
  rw [locator_eq_rescaled_coefficients ht rep]
  fin_cases j <;>
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coordinates] <;>
    norm_num

/-- A nonzero proportionality of locator differences over the challenge field
becomes equality of normalized directions on the rotated base-field triples. -/
theorem direction_eq_of_shifted_locators {shift : Fin 16} {Ea Eb Ec : Finset (Fin 16)}
    {a b c : Triple} {s : RSField} (ha : ordered a) (hb : ordered b) (hc : ordered c)
    (repA : support a = Ea.image (rotate shift)) (repB : support b = Eb.image (rotate shift))
    (repC : support c = Ec.image (rotate shift)) (nonzero : s ≠ 0)
    (related : parameters.capacityVanishingPolynomial Eb - parameters.capacityVanishingPolynomial Ea =
      s • (parameters.capacityVanishingPolynomial Ec - parameters.capacityVanishingPolynomial Ea)) :
    direction a b = direction a c := by
  apply normalize_eq_of_proportional _ _ s nonzero
  intro j
  simp only [coordinates_sub, map_sub]
  apply mul_left_cancel₀ (pow_ne_zero (j.val + 1) (rescale_ne_zero shift))
  rw [mul_sub, mul_left_comm _ s, mul_sub]
  have coeffEq := congrArg (fun p : RSField[X] => p.coeff (2 - j.val)) related
  simpa only [coeff_sub, coeff_smul, locator_coefficient ha repA j, locator_coefficient hb repB j,
    locator_coefficient hc repC j, smul_eq_mul] using coeffEq

end ProximityCoding.MCA.Syndrome.Sixteen
