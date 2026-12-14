module
public import P.M95185

@[expose] public section

namespace w387988.w514921

open Polynomial

theorem w089477 : w001274 := by
  intro f hf
  obtain ⟨w, hw, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  set q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  have hw0 : w ≠ 0 := nonZeroDivisors.ne_zero hw
  have w190203 : q ≠ 0 := (IsLocalization.integerNormalization_eq_zero_iff le_rfl f).not.mpr hf
  have hu0 : q.content ≠ 0 := content_eq_zero_iff.not.mpr w190203
  obtain ⟨e, c, he, hc⟩ := exists_sq_mul_squarefree (q.content * w)
  have he0 : e ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hu0 hw0 (by simpa using he.symm)
  refine ⟨c, e / w, q.primPart, hc, by positivity, q.isPrimitive_primPart, ?_⟩
  have w428092 : C (w : ℚ) * f = C (q.content : ℚ) * q.primPart.map (Int.castRingHom ℚ) := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) q.eq_C_content_mul_primPart
    rw [Polynomial.map_mul, map_C, ← algebraMap_int_eq, hq, zsmul_eq_mul, ← C_eq_intCast] at h
    simpa using h
  have w639332 : (c : ℚ) * (e / w) ^ 2 = q.content / w := by
    have : ((e ^ 2 * c : ℤ) : ℚ) = ((q.content * w : ℤ) : ℚ) := by rw [he]
    push_cast at this
    field_simp
    linear_combination this
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw0
  apply mul_left_cancel₀ (C_ne_zero.mpr hw')
  rw [w428092, w639332, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hw']

end w387988.w514921
