import P.M26430
import P.M44677

namespace w439130.w902588

open scoped NNReal

theorem w200768 : w065274 := by
  intro hC Ω V _ _ _ b ν ν' W hν hν'
  obtain ⟨r, e, c, hs, he, hce, -⟩ := hC Ω V b ν ν' W hν hν'
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i hi
    have h1 := hce.apply i
    simp only [hi, zero_smul] at h1
    rw [hce.v558892] at h1
    exact zero_ne_one h1
  classical
  let d : Fin r → Ω := fun i => if b (c i) ≤ 1 then c i else 1
  have w579870 : ∀ i, d i ≠ 0 := fun i => by
    simp only [d]; split_ifs
    · exact hc0 i
    · exact one_ne_zero
  have hmax : ∀ i, max (b (d i)) (b (d i / c i)) = 1 := by
    intro i
    have hbc : b (c i) ≠ 0 := (Valuation.ne_zero_iff b).mpr (hc0 i)
    simp only [d]
    split_ifs with h
    · rw [div_self (hc0 i), map_one]; exact max_eq_right h
    · rw [map_one, one_div, map_inv₀]
      exact max_eq_left (inv_le_one_of_one_le₀ (not_le.mp h).le)
  refine ⟨r, fun i => d i • e i, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le, ← hs]
      rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [← hs, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have : e i = (d i)⁻¹ • (d i • e i) := by rw [smul_smul, inv_mul_cancel₀ (w579870 i), one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro a
    have h1 : ∑ i, a i • d i • e i = ∑ i, (a i * d i) • e i := by simp [smul_smul]
    have h2 : ∑ i, a i • d i • e i = ∑ i, (a i * d i / c i) • (c i • e i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul, div_mul_cancel₀ _ (hc0 i)]
    have e1 : ν (∑ i, a i • d i • e i) = Finset.univ.sup fun i => b (a i * d i) := by
      rw [h1]; exact he _
    have e2 : ν' (∑ i, a i • d i • e i) = Finset.univ.sup fun i => b (a i * d i / c i) := by
      rw [h2]; exact hce _
    show max (ν (∑ i, a i • d i • e i)) (ν' (∑ i, a i • d i • e i)) = _
    rw [e1, e2, ← Finset.sup_sup]
    refine Finset.sup_congr rfl fun i _ => ?_
    simp only [Pi.sup_apply]
    rw [mul_div_assoc, map_mul, map_mul, ← mul_max_of_nonneg _ _ (by positivity), hmax i, mul_one]

end w439130.w902588
