module

public import P.M00699
public import P.M67811
public import P.M93831
public import P.M71805

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w698158

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w355885 : ∀ c' : ℕ, ∃ w269188 C₀ : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {sc : w816080} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50), 1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η M →
    100 ≤ z → z ≤ w743383 → sc.n * Real.log sc.Y ≤ z → w920300.w698470 c' sc (w920300.w502244.w763012.w827927 hh hη w018422 0 (w771498.w355499 η)) Θ z := by
  intro c'
  refine ⟨c', 3, fun ce hce => ⟨c' + 1, ?_⟩⟩
  intro B x w743383 Θ sc h η M z hh hη w018422 hx st hz w906441 hnz
  have hcc : c' ≤ c' + 1 := by omega
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) st.step.ge
  have w671688 : Θ ≤ sc.T := le_trans (le_self_pow₀ w650868 (by omega)) st.step.pow_le
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans st.w370779.w712866
  have w646872 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  set g := w920300.w502244.w763012.w827927 hh hη w018422 0 (w771498.w355499 η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have w445158 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have w033601 : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have w031357 : (0 : ℤ) ≤ w771498.w355499 η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg w445158.le hη.le)
  have w911907 : ((g.K : ℕ) : ℤ) = w771498.w355499 η := by
    show (((w771498.w355499 η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg w031357, sub_zero]
  have w205450 : (g.K : ℝ) = ((w771498.w355499 η : ℤ) : ℝ) := by
    have h2 : ((g.K : ℕ) : ℝ) = (((g.K : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h2, w911907]
  have hK1 : (g.K : ℝ) ≤ Real.log 1.8 / η + 1 := by
    rw [w205450]
    exact (Int.ceil_lt_add_one _).le
  have w491383 : (g.K : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hK1 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have w574062 : (g.K : ℝ) ≤ Θ := by
    have hinv : η⁻¹ ≤ Θ := st.step.eta
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul w033601 hinv (inv_nonneg.2 hη.le) (by norm_num)
    have h3 : (100 : ℝ) ≤ Θ := st.step.ge
    linarith
  have w350500 : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  have w611488 : Real.exp (g.K * g.η) ≤ 2 := by
    show Real.exp ((g.K : ℝ) * η) ≤ 2
    have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 w491383
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
    have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 w018422
    linarith
  have w831171 : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hcc)
  have w080981 : w111917 c' sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, w574062.trans w671688, w611488.trans (by linarith [sc.w487912]), ?_, ?_, ?_, st.w370779.w537392,
      fun P hP => ⟨(st.w370779.thin P hP).1, (st.w370779.thin P hP).2.trans ?_⟩, st.w370779.w272391⟩
    · rw [st.w370779.w314360]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 hce)
    · rw [hβ]
      exact st.w370779.w669941
    · rw [hβ]
      exact (pow_le_pow_right₀ w857782 hcc).trans st.w370779.w712866
    · rw [hβ]
      exact (pow_le_pow_right₀ w646872 hcc).trans st.w370779.w406919
    · rw [hβ]
      exact (pow_le_pow_right₀ w646872 hcc).trans st.w370779.w659948
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hn : (sc.n : ℝ) ≤ z := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra w713276
      rw [Finset.not_nonempty_iff_eq_empty] at w713276
      have h1 := sc.ω.w654244
      rw [w713276, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ sc.Y := by
      have h1 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P hP
      exact le_trans h1 (sc.w694196 P hP).2
    have w166399 : Real.exp 1 ≤ 3 := by
      have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num)
      linarith [(abs_le.1 h1).2]
    have w146394 : 1 ≤ Real.log sc.Y := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  refine ⟨w080981, hz, w906441.trans st.w183412, (pow_le_pow_right₀ w650868 hcc).trans st.step.pow_le, hn, hnz, w574062, w611488,
    ?_, ?_⟩
  · show η ≤ (z ^ 3)⁻¹
    have w333658 : (0 : ℝ) < z := by linarith
    have h1 : w743383 ^ (-((3 : ℕ) : ℝ)) = (w743383 ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by linarith [st.w625377]), Real.rpow_natCast]
    have h2 := st.w551512
    rw [h1] at h2
    exact h2.trans (inv_anti₀ (pow_pos w333658 3) (pow_le_pow_left₀ w333658.le w906441 3))
  · rw [hβ]
    exact (pow_le_pow_right₀ w646872 hcc).trans st.w370779.w919198

end w920300.v468098.w167928.w698158
