module
public import P.M64125

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

theorem w267874 {q : ℚ[X]} {e H : ℕ} (w190203 : q ≠ 0) (hq : w367886 q e H)
    (F : Type) [Field F] [NumberField F] (x : F) (hx : aeval x q = 0) : ht x ≤ w558655 e H := by
  have hq' := hq
  obtain ⟨m, hm0, w701725, -⟩ := hq
  have hH : 1 ≤ H := le_trans hm0 w701725
  have h1 : w367886 (1 : ℚ[X]) e H := by
    refine ⟨1, Nat.one_pos, hH, ?_, fun i => ?_⟩
    · simp
    · by_cases hi : i = 0
      · exact ⟨1, by exact_mod_cast hH, by simp [hi]⟩
      · exact ⟨0, by simp, by simp [hi, Polynomial.coeff_one]⟩
  have h := w451622 (p := q) (q := 1) isCoprime_one_right hq' h1 F x
  have w363424 : q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hx
    exact w190203 (by rw [eq_C_of_natDegree_eq_zero h0, (map_eq_zero_iff _ (algebraMap ℚ F).injective).1 hx,
      C_0])
  have w774704 : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h0 : ht (0 : F) = 0 := by simp [ht, Height.logHeight₁_zero]
  simp only [hx, map_one, div_one, h0, natDegree_one, Nat.zero_le, max_eq_left, zero_sub, abs_neg] at h
  calc ht x ≤ q.natDegree * ht x :=
        le_mul_of_one_le_left w774704 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 w363424)
    _ ≤ |q.natDegree * ht x| := le_abs_self _
    _ ≤ w558655 e H := h

end w387988
