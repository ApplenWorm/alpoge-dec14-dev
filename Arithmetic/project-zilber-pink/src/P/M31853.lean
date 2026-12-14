module
public import P.M97227

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w131175
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v993887 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478)
      (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → w131897 → w778835 w.D ω),
      w896872 K w340002 a Λ X pos ω W →
    w.w231743 sc.ω ∧ w.w809109 ≤ sc.T ∧ (1 : ℝ) < sc.lo ∧ Loc (fun o α => W α o) ∧ w369767 (fun o α => W α o) ∧
      Real.log (Fintype.card (κ → w778835 w.D ω)) ≤ sc.G := by
  refine ⟨1, fun c hc cF _ w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X pos ω _ W hG => ?_⟩
  obtain ⟨⟨_, w643445⟩, w144036⟩ := K.w654594
  obtain ⟨_, w875379, w881279⟩ := w144036
  obtain ⟨_, _, w874779, w691213, -⟩ := w643445
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w533739 : (100 : ℝ) ≤ w465045 := K.w509209
  refine ⟨w875379.w131364, ?_, ?_, ?_, ?_, ?_⟩
  · rcases le_total w.w809109 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 (by norm_num)).trans w881279
  · have hβ : (100 : ℝ) ≤ g.β :=
      hT.trans ((le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.T) (by omega)).trans w874779)
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    exact h1.trans_le ((le_self_pow₀ h1.le (by omega)).trans w691213)
  · exact Loc.comp hG.w650407.1 Prod.snd
  · exact w369767.snd (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.w650407
  · have w743664 : w465045 ^ 2 ≤ sc.G := by
      have h2 : w465045 ^ 2 ≤ w465045 ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 := sc.w935568
      rw [K.T_eq] at h3
      linarith
    have w736210 : (0 : ℝ) ≤ sc.G := (sq_nonneg w465045).trans w743664
    have hcard : (Fintype.card (κ → w778835 w.D ω) : ℝ) =
        ((ω : ℝ) ^ Fintype.card w.D) ^ Fintype.card κ := by
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow]
    rw [hcard, Real.log_pow, Real.log_pow]
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α⟩⟩
    · rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
      exact w736210
    · have w700684 : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      have w030810 : 0 ≤ Real.log ω :=  Real.log_nonneg w700684
      obtain ⟨w307765, -, w757490⟩ := hG.w033691.2 (pos α)
      have w910240 := hG.side α
      have w404670 : (0 : ℝ) < sc.T := by linarith
      have hτ1 : sc.τ ≤ 1 := by
        have he1 : sc.e / sc.T ≤ 1 :=   by
          have h4 : 1 / sc.T ≤ 1 :=     by rw [div_le_one w404670]; linarith
          rw [div_le_one w404670]
          have := sc.w174030
          have h5 : 1 / sc.T ≤ sc.T     := h4.trans (by linarith)
          linarith
        calc sc.τ ≤ (sc.e / sc.T) ^     4 := sc.w840497
          _ ≤ 1 := pow_le_one₀ (div_nonneg sc.w126749.le w404670.le) he1
      have w332728 : (0 : ℝ) < w340002 (pos α) := by exact_mod_cast Nat.pos_of_ne_zero w307765
      have w579870 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      have hdl : (Fintype.card w.D :    ℝ) * Real.log ω ≤ w465045 := by
        rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
        · rw [hd, Nat.cast_zero, zero_mul]
          linarith
        · have w110546 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
          have w859099 : (ω : ℝ) ≤ w340002 (pos α) := by
            nlinarith [mul_nonneg (sub_nonneg.2 hτ1) w332728.le,
              mul_nonneg (sub_nonneg.2  w110546) (by linarith : (0 : ℝ) ≤ ω)]
          calc (Fintype.card w.D : ℝ)   * Real.log ω
              ≤ Fintype.card w.D * Real.log (w340002 (pos α)) :=
                mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) w859099) w579870
            _ ≤ w465045 := w757490
      calc (Fintype.card κ : ℝ) * ((Fintype.card w.D : ℝ) * Real.log ω) ≤ w465045 * w465045 :=
            mul_le_mul K.card hdl (mul_nonneg w579870 w030810) (by linarith)
        _ = w465045 ^ 2 := by ring
        _ ≤ sc.G := w743664

end w883580.Field.v690086.w993584.w198344.w131175
