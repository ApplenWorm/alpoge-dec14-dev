module
public import P.M54281

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Matrix
open scoped MatrixGroups

namespace w007565

theorem w747392 {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ w808351 J) : -g ∈ w808351 J := by
  simp only [w808351, Finset.mem_filter, Finset.mem_univ, true_and,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_inj] at hg ⊢
  rcases hg with h | h
  · exact Or.inl h
  · exact Or.inr (neg_eq_iff_eq_neg.mpr h)

theorem w852536 {p : ℕ} [Fact p.Prime] {β β' : ZMod p} {v v' : Fin 3 → ZMod p}
    (w573381 : v ⬝ᵥ v ≠ 0) (hlen : v' ⬝ᵥ v' = v ⬝ᵥ v) (h : β • v = β' • v') : β' = β ∨ β' = -β := by
  have hd : (β • v) ⬝ᵥ (β • v) = (β' • v') ⬝ᵥ (β' • v') := by rw [h]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hlen] at hd
  have hsq : β' ^ 2 = β ^ 2 := by
    apply mul_right_cancel₀ w573381
    linear_combination -hd
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

end w007565

open w007565 in
theorem w993543 : w007565 := by
  intro hinj p _ hp J w592256 w557112 g hg g' hg' v v' w573381 hlen w754179 w747106 hq w920957
  rcases w852536 w573381 hlen w920957 with hβ | hβ
  · have hc : g' 1 0 = g 1 0 := _root_.inv_inj.mp hβ
    have ha : g' 0 0 = g 0 0 := by
      rw [hc] at hq
      exact ((div_left_inj' w754179).mp hq).symm
    refine Or.inl ⟨(hinj p hp J w592256 w557112 g hg g' hg' ha.symm hc.symm).symm, ?_⟩
    rw [hβ] at w920957
    exact (smul_right_injective _ (inv_ne_zero w754179) w920957).symm
  · have hc : g' 1 0 = -g 1 0 := by rw [← _root_.inv_inj, inv_neg, hβ]
    have ha : g' 0 0 = -g 0 0 := by
      rw [hc, div_neg, eq_neg_iff_add_eq_zero, ← add_div, div_eq_zero_iff] at hq
      rcases hq with hq | hq
      · linear_combination hq
      · exact absurd hq w754179
    have hng := w747392              hg
    refine Or.inr ⟨(hinj p hp J w592256 w557112 (-g) hng g' hg' ?_ ?_).symm, ?_⟩
    · simp [Matrix.SpecialLinearGroup.coe_neg, ha]
    · simp [Matrix.SpecialLinearGroup.coe_neg, hc]
    · rw [hβ, neg_smul, ← smul_neg] at w920957
      have := (smul_right_injective _ (inv_ne_zero w754179) w920957)
      rw [this, neg_neg]

end w439130.v262029.v131027
