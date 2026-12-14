import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w545445

variable {k : Type} [Field k]

theorem w328141 {G : k[X]} (hG : Squarefree G) : Squarefree G.mirror := by
  intro q hq
  have w736210 : G ≠ 0 := hG.ne_zero
  obtain ⟨s, hs⟩ := hq
  have h2 : q.mirror * q.mirror ∣ G := by
    refine ⟨s.mirror, ?_⟩
    rw [← mirror_mul_of_domain, ← mirror_mul_of_domain, ← hs, mirror_mirror]
  have hu := hG _ h2
  have w190203 : q ≠ 0 := by
    rintro rfl
    apply w736210
    rw [← mirror_mirror (p := G), hs]
    simp
  have hd : q.natDegree = 0 := by
    rw [← mirror_natDegree]
    exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hd]
  refine isUnit_C.mpr (Ne.isUnit ?_)
  intro h0
  apply w190203
  rw [eq_C_of_natDegree_eq_zero hd, h0, C_0]

theorem w841320 {G : k[X]} (hG : G.Separable) : G.reverse.Separable := by
  let φ := algebraMap k (AlgebraicClosure k)
  have hm : (G.map φ).Separable := hG.map
  have hsq : Squarefree (G.map φ).mirror := w328141 hm.squarefree
  have hsep : (G.map φ).mirror.Separable := PerfectField.separable_iff_squarefree.mpr hsq
  have w501435 : (G.map φ).reverse.Separable :=
    hsep.of_dvd ⟨X ^ (G.map φ).natTrailingDegree, rfl⟩
  have he : (G.map φ).reverse = G.reverse.map φ := by
    rw [reverse, reverse, natDegree_map, reflect_map]
  rw [he] at w501435
  exact (separable_map φ).mp w501435

theorem w618479 {G : k[X]} (hG : G.Separable) : G.natTrailingDegree ≤ 1 := by
  by_contra h
  replace h := not_le.mp h
  have hX : X ^ 2 ∣ G := X_pow_dvd_iff.mpr fun d hd =>
    coeff_eq_zero_of_lt_natTrailingDegree (lt_of_lt_of_le hd h)
  rw [pow_two] at hX
  exact not_isUnit_X (hG.squarefree X hX)

end w545445

theorem w545445 : v529054 := by
  intro k K _ _ _ g G hG
  obtain ⟨_, hsep, w795580, _⟩ := hG
  have hR : reflect (2 * g + 2) G = G.reverse := by rw [reverse, w795580]
  refine ⟨?_, ?_, ?_⟩
  · rw [hR]; exact w545445.w841320 hsep
  · rw [hR, reverse_natDegree, w795580]
    have := w545445.w618479 hsep
    omega
  · intro x y ⟨w592256, hy, hadj⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact w592256 (isAlgebraic_zero)
    refine ⟨?_, ?_, ?_⟩
    · intro h
      exact w592256 (IsAlgebraic.inv_iff.mp h)
    · let _ : Invertible x := invertibleOfNonzero hx0
      have key := eval₂_reflect_mul_pow (algebraMap k K) x (2 * g + 2) G w795580.le
      rw [invOf_eq_inv] at key
      rw [aeval_def, div_pow, ← pow_mul, hy, aeval_def, ← key]
      rw [show (g + 1) * 2 = 2 * g + 2 by ring]
      field_simp
    · rw [eq_top_iff, ← hadj]
      rw [adjoin_le_iff]
      intro z hz
      rcases hz with h | h <;> rw [h]
      · have : x⁻¹ ∈ adjoin k {x⁻¹, y / x ^ (g + 1)} := subset_adjoin k _ (by simp)
        simpa using inv_mem this
      · have h1 : y / x ^ (g + 1) ∈ adjoin k {x⁻¹, y / x ^ (g + 1)} :=
          subset_adjoin k _ (by simp)
        have h2 : x⁻¹ ∈ adjoin k {x⁻¹, y / x ^ (g + 1)} := subset_adjoin k _ (by simp)
        have h3 := mul_mem h1 (pow_mem (inv_mem h2) (g + 1))
        rw [inv_inv, div_mul_cancel₀ _ (pow_ne_zero _ hx0)] at h3
        exact h3

end w439130.w705092.w113691
