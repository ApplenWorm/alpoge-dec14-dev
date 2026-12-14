import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.K.w891315
open Polynomial

variable {R : ℕ} {P : ℤ[X]} {K : Type} [Field K] {z : K} (p0 : P ≠ 0) (c : ∀ i, |P.coeff i| ≤ R)
include p0 c
theorem w225675 {z : ℂ} (e : aeval z P = 0) : ‖z‖ ≤ R + 1 := by
  have i := (Int.castRingHom ℂ).injective_int
  have h := (IsRoot.norm_lt_cauchyBound ((Polynomial.map_ne_zero_iff i).2 p0) (a := z) (by rwa [IsRoot, eval_map])).le
  refine NNReal.coe_le_coe.2 (h.trans (add_le_add_left (div_le_of_le_mul₀ zero_le zero_le ((Finset.sup_le (a := (R : NNReal))
    fun j _ => ?_).trans (le_mul_of_one_le_right zero_le ?_))) 1))
  · rw [coeff_map, ← NNReal.coe_le_coe, coe_nnnorm, eq_intCast, Complex.norm_intCast]
    simpa only [Int.cast_abs, Int.cast_natCast, NNReal.coe_natCast] using (Int.cast_le (R := ℝ)).2 (c j)
  · rw [leadingCoeff_map_of_injective i, ← NNReal.coe_le_coe, coe_nnnorm, eq_intCast, Complex.norm_intCast]
    simpa only [Int.cast_abs, Int.cast_one, NNReal.coe_one] using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs (leadingCoeff_ne_zero.2 p0))
theorem v308409 (d : P.natDegree ≤ R) (e : aeval z P = 0) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ R ∧ (∀ i, |Q.coeff i| ≤ R) ∧ aeval z⁻¹ Q = 0 := by
  obtain rfl | h := eq_or_ne z 0
  · exact ⟨P, p0, d, c, by rwa [inv_zero]⟩
  let := invertibleOfNonzero h
  exact ⟨P.reverse, mt reverse_eq_zero.1 p0, P.reverse_natDegree_le.trans d, fun i => coeff_reverse P i ▸ c _,
    (eval₂_reverse_eq_zero_iff _ z P).2 e⟩
theorem int (e : aeval z P = 0) : IsIntegral ℤ (R.factorial * z) := by
  obtain ⟨m, h⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (n := R)
    (Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 p0)) (by have := c P.natDegree; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this)))
  rw [← Int.cast_natCast, h, mul_comm _ m, ← zsmul_eq_mul, mul_smul]
  exact (isIntegral_leadingCoeff_smul P z e).smul m
theorem den {q : ℚ} (e : aeval q P = 0) : q.den ≤ R := by
  obtain ⟨n, h⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P q e)
  have l := leadingCoeff_ne_zero.2 p0
  have : (q.den : ℤ) ∣ P.leadingCoeff := by
    rw [show q = Rat.divInt n P.leadingCoeff by
      rw [Rat.divInt_eq_div, eq_div_iff (Int.cast_ne_zero.2 l), mul_comm, ← zsmul_eq_mul, ← h]; rfl]
    exact Rat.den_dvd _ _
  exact_mod_cast (Int.le_abs_of_dvd l this).trans (c _)
omit p0 c
theorem v509008 {V : ValuationSubring K} {p n : ℕ} (l : V.valuation p < 1) (h : n.Coprime p) (i : IsIntegral ℤ (n * z)) : z ∈ V := by
  obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  obtain ⟨a, b, s⟩ := Nat.isCoprime_iff_coprime.2 h
  have k : ∀ (a : ℤ) (x : K), V.valuation (a * x) ≤ V.valuation x := fun a x =>
    (map_mul _ _ _).trans_le (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (intCast_mem V a)))
  have u : 1 ≤ V.valuation n := not_lt.1 fun m => (V.valuation.map_add_lt ((k a n).trans_lt m) ((k b p).trans_lt l)).ne (by
    rw [show (a : K) * n + b * p = 1 by exact_mod_cast congrArg (Int.cast : ℤ → K) s, map_one])
  exact (V.valuation_le_one_iff z).1 ((le_mul_of_one_le_left' u).trans
    ((map_mul _ _ _).symm.trans_le (e ▸ (V.valuation_le_one_iff _).2 y.2)))

end w399838.K.w891315
