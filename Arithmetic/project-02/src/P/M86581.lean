import P.M26430

noncomputable section

namespace w439130.w902588

open scoped NNReal

namespace w141245

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r : ℕ}

theorem w080698 (b : Valuation Ω ℝ≥0) (M : Matrix (Fin r) (Fin r) Ω) :
    b M.det ≤ ∏ i, Finset.univ.sup fun k => b (M i k) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Valuation.map_sum_le b fun σ _ => ?_
  have hs : b (Equiv.Perm.sign σ • ∏ i, M.transpose (σ i) i) = b (∏ i, M.transpose (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hs, map_prod]
  refine Finset.prod_le_prod fun i _ => ?_
  exact Finset.le_sup (f := fun k => b (M i k)) (Finset.mem_univ (σ i))

theorem w865623 (h g : Matrix (Fin r) (Fin r) Ω) (e : Fin r → V) (i : Fin r) :
    ∑ j, h i j • ∑ k, g j k • e k = ∑ k, (h * g) i k • e k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem w501640 (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (e : Fin r → V)
    (g : Matrix (Fin r) (Fin r) Ω) (he : w430315 b ν e) :
    w907786 Ω ν (fun i => ∑ j, g i j • e j) =
      ⨅ h : Matrix.SpecialLinearGroup (Fin r) Ω,
        ∏ i, Finset.univ.sup fun k => b ((h.1 * g) i k) := by
  unfold w907786
  congr 1
  funext h
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [w865623, he]

theorem w460964 (b : Valuation Ω ℝ≥0) (g : Matrix (Fin r) (Fin r) Ω) :
    ∃ h : Matrix.SpecialLinearGroup (Fin r) Ω,
      ∏ i, Finset.univ.sup (fun k => b ((h.1 * g) i k)) ≤ b g.det := by
  classical
  by_cases hg : g.det = 0
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hg
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw0
    set u : Matrix (Fin r) (Fin r) Ω := Matrix.updateRow 1 k ((w k)⁻¹ • w) with hu
    have w557112 : u.det = 1 := by
      rw [hu, ← Matrix.transpose_one, Matrix.updateRow_transpose, Matrix.det_transpose,
        ← Matrix.cramer_apply, Matrix.cramer_one]
      simpa using inv_mul_cancel₀ hk
    refine ⟨⟨u, w557112⟩, ?_⟩
    have w908846 : ∀ j, (u * g) k j = 0 := by
      intro j
      have := congr_fun hw j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      simp [hu, Matrix.mul_apply, Matrix.updateRow_self, mul_assoc, ← Finset.mul_sum, this]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [w908846])]
    exact zero_le
  · rcases isEmpty_or_nonempty (Fin r) with hr | ⟨⟨k⟩⟩
    · exact ⟨1, by simp [Matrix.det_isEmpty]⟩
    have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
    set d : Fin r → Ω := Pi.mulSingle k g.det with hd
    have w728137 : ∏ i, d i = g.det := by simp [hd]
    have w557112 : (Matrix.diagonal d * g⁻¹).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_diagonal, w728137, Matrix.det_nonsing_inv]
      simpa using mul_inv_cancel₀ hg
    refine ⟨⟨_, w557112⟩, le_of_eq ?_⟩
    have hmul : (Matrix.diagonal d * g⁻¹) * g = Matrix.diagonal d := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    simp only [hmul]
    have hsup : ∀ i, (Finset.univ.sup fun j => b (Matrix.diagonal d i j)) = b (d i) := by
      intro i
      refine le_antisymm (Finset.sup_le fun j _ => ?_) ?_
      · by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.diagonal_apply_ne _ hij]
      · simpa using Finset.le_sup (f := fun j => b (Matrix.diagonal d i j)) (Finset.mem_univ i)
    simp only [hsup, ← map_prod, w728137]

end w141245

open w141245 in
theorem w916555 : w921496 := by
  intro Ω V _ _ _ b ν r e g he
  rw [w501640 b ν e g he]
  obtain ⟨h₀, hh₀⟩ := w460964 b g
  refine le_antisymm ((ciInf_le (OrderBot.bddBelow _) h₀).trans hh₀) (le_ciInf fun h => ?_)
  calc b g.det = b (h.1 * g).det := by rw [Matrix.det_mul, h.2, one_mul]
    _ ≤ _ := w080698 b _

end w439130.w902588
