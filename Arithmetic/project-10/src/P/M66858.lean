module

public import P.M92196

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module WeierstrassCurve

variable {F : Type} [Field F] [NumberField F]

private lemma w195613 {x : WithZero (Multiplicative ℤ)}
    (h : WithZero.exp (-1) < x) : 1 ≤ x := by
  have hx : x ≠ 0 := ne_zero_of_lt h
  rw [← WithZero.exp_zero, ← WithZero.le_log_iff_exp_le hx]
  have := (WithZero.lt_log_iff_exp_lt hx).2 h
  omega

private lemma w451559 (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_natCast_nonneg _

private lemma w589791 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h₁ : v.valuation F W.a₁ ≤ 1) (h₂ : v.valuation F W.a₂ ≤ 1)
    (h₃ : v.valuation F W.a₃ ≤ 1) (h₄ : v.valuation F W.a₄ ≤ 1) (h₆ : v.valuation F W.a₆ ≤ 1)
    (hinv : v.valuation F W.Δ⁻¹ ≤ 1) : v405730 v W = 0 := by
  have w159613 : w029572 v W = 0 := by
    refine Nat.sInf_eq_zero.2 (Or.inl ⟨W, ⟨⟨1, (one_smul _ _).symm⟩, ?_⟩, ?_⟩)
    · simp only [w737083, w601363, Nat.cast_zero, neg_zero, WithZero.exp_zero]
      exact ⟨h₁, h₂, h₃, h₄, h₆⟩
    · have hpos : 0 < v.valuation F W.Δ := by
        rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
        exact hΔ
      rw [map_inv₀, inv_le_one₀ hpos] at hinv
      simp only [w601363, not_le]
      exact lt_of_lt_of_le (by simp) hinv
  simp [v405730, w159613]

private lemma w945585 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h : v405730 v W = 1) : 1 < v.valuation F (w420111 W) := by
  have w159613 : w029572 v W ≠ 0 := by
    intro h0
    simp [v405730, h0] at h
  obtain ⟨W', ⟨⟨C, rfl⟩, hint⟩, -, hc₄⟩ : ∃ W', w116968 v W W' ∧
      ¬ w601363 v W'.Δ (w029572 v W + 1) ∧ ¬ w601363 v W'.c₄ 1 := by
    by_contra w713276
    simp [v405730, w159613, w713276] at h
  have w157548 : w601363 v (C • W).Δ 1 := by
    by_contra hnd
    exact w159613 (Nat.sInf_eq_zero.2 (Or.inl ⟨C • W, ⟨⟨C, rfl⟩, hint⟩, by simpa using hnd⟩))
  have w870431 : (C • W).Δ ≠ 0 := by
    rw [variableChange_Δ]
    exact mul_ne_zero (by simp) hΔ
  have hj : w420111 W = (C • W).c₄ ^ 3 / (C • W).Δ := by
    rw [w420111, variableChange_c₄, variableChange_Δ]
    field_simp
  have hc : 1 ≤ v.valuation F (C • W).c₄ :=
    w195613 (by simpa [w601363] using hc₄)
  rw [hj, map_div₀, map_pow, lt_div_iff₀ ((Valuation.pos_iff _).2 w870431), one_mul]
  calc v.valuation F (C • W).Δ ≤ WithZero.exp (-1) := by simpa [w601363] using w157548
    _ < 1 := by simp
    _ ≤ v.valuation F (C • W).c₄ ^ 3 := one_le_pow₀ hc

private lemma w790998 (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    (v405730 v W : ℝ) ≤ (if 1 < v.valuation F (w420111 W) then 1 else 0) +
      2 * (if v405730 v W = 2 then 1 else 0) := by
  have hle : v405730 v W ≤ 2 := by
    unfold v405730
    split_ifs <;> omega
  rcases (by omega : v405730 v W = 0 ∨ v405730 v W = 1 ∨ v405730 v W = 2) with h | h | h
  · rw [h]
    split_ifs <;> norm_num
  · simp only [h, w945585 v W hΔ h, ↓reduceIte]
    norm_num
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num

theorem w627525 : w862766 := by
  intro F _ _ W hΔ
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hL : ∀ v, 0 ≤ L v := fun v => w451559 v
  have w081924 : 0 ≤ w824604 W :=
    div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => hL v) (Nat.cast_nonneg _)
  refine ⟨?_, w081924⟩
  let S : Set (HeightOneSpectrum (𝓞 F)) :=
    HeightOneSpectrum.Support (𝓞 F) W.a₁ ∪ HeightOneSpectrum.Support (𝓞 F) W.a₂ ∪
      HeightOneSpectrum.Support (𝓞 F) W.a₃ ∪ HeightOneSpectrum.Support (𝓞 F) W.a₄ ∪
      HeightOneSpectrum.Support (𝓞 F) W.a₆ ∪ HeightOneSpectrum.Support (𝓞 F) W.Δ⁻¹ ∪
      HeightOneSpectrum.Support (𝓞 F) (w420111 W)
  have hS : S.Finite := by
    simp only [S]
    repeat' apply Set.Finite.union
    all_goals exact HeightOneSpectrum.Support.finite _ _
  have w500537 : ∀ v ∉ S, v405730 v W = 0 := by
    intro v w573381
    simp only [S, Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq, not_or,
      not_lt] at w573381
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₆⟩, hinv⟩, -⟩ := w573381
    exact w589791 v W hΔ h₁ h₂ h₃ h₄ h₆ hinv
  have w937357 : ∀ v ∉ S, ¬ 1 < v.valuation F (w420111 W) := fun v w573381 h =>
    w573381 (Set.mem_union_right _ h)
  have e₁ : ∑ᶠ v, (v405730 v W : ℝ) * L v = ∑ v ∈ hS.toFinset, (v405730 v W : ℝ) * L v := by
    refine finsum_eq_sum_of_support_subset _ fun v w573381 => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [w500537 v h] at w573381
  have e₂ : ∑ᶠ (v) (_ : 1 < v.valuation F (w420111 W)), L v =
      ∑ v ∈ hS.toFinset, if 1 < v.valuation F (w420111 W) then L v else 0 := by
    simp only [finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v w573381 => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [w937357 v h] at w573381
  have e₃ : ∑ᶠ (v) (_ : v405730 v W = 2), L v =
      ∑ v ∈ hS.toFinset, if v405730 v W = 2 then L v else 0 := by
    simp only [finsum_eq_if]
    refine finsum_eq_sum_of_support_subset _ fun v w573381 => ?_
    rw [Set.Finite.coe_toFinset]
    by_contra h
    simp [w500537 v h] at w573381
  simp only [w372971, w280357, w824604]
  rw [e₁, e₂, e₃, mul_div_assoc', ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) (Nat.cast_nonneg _)
  calc (v405730 v W : ℝ) * L v ≤ ((if 1 < v.valuation F (w420111 W) then 1 else 0) +
      2 * (if v405730 v W = 2 then 1 else 0)) * L v :=
        mul_le_mul_of_nonneg_right (w790998 v W hΔ) (hL v)
    _ = _ := by split_ifs <;> ring

end w387988
