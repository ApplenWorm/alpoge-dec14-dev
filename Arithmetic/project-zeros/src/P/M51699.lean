module
public import P.M09698
public import P.M34272

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w065548.w324553

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w460617 : ∃ C₀ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ) (C : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 → C₀ ≤ C →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → ∀ v : v617641,
      v477383.w790130 (w889322.smul (w364621 v) (v211162 (w := w) m v (w877402 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := by
  refine ⟨8, 1, ?_⟩
  intro c hc w sc g _ ε Θ r κ m N _ ϖ i₀ kl w202795 C w712974 hC 𝓔 hinj w223642 w279686 w594416 R hR1 v
  have hΘ : (100 : ℝ) ≤ Θ := w712974.w076532
  have hm1 : 1 ≤ m := w712974.w562341
  have w293533 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have w394628 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast w712974.w340158) w712974.r_le
  have w263410 : (κ : ℝ) ≤ Θ := w712974.w823281
  have w318966 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hϖ : 0 < (ϖ : ℝ) := by
    rw [w712974.w631386]
    have := g.w751549
    positivity
  have w067852 : (8 : ℝ) ≤ C := by exact_mod_cast hC
  have w154330 : Real.log sc.T ≤ Θ := by
    have hε0 : 0 < ε := w712974.ε_pos
    have w316566 : ε ≤ 1 / 10 := w712974.w421817
    have w376869 : (1 : ℝ) ≤ (C : ℝ) / ε := by rw [le_div_iff₀ hε0]; linarith
    have hp : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ r := one_le_pow₀ w376869
    have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
    have hN := w712974.w265841
    have w665134 : sc.T ≤ (N : ℝ) := by
      have : sc.T ^ c ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by positivity) hp
      linarith
    exact (Real.log_le_log w404670 w665134).trans w712974.w701021
  set w905580 : ℝ := max w223642 1 with w664383
  have h1 : 1 ≤ w905580 := le_max_right _ _
  have hR' : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w905580 := fun x α => (w279686 x α).trans (le_max_left _ _)
  set σ : ℝ := 2 * Θ ^ 2 with w978826
  have hσ : 1 ≤ σ := by nlinarith
  have w873795 : (κ : ℝ) * (m + 1) * Real.log (3 * w905580) ≤ σ ^ 2 := by
    have w406896 : Real.log w905580 ≤ Θ ^ 2 := by
      rcases le_total w223642 1 with h | h
      · rw [w664383, max_eq_right h, Real.log_one]; positivity
      · rw [w664383, max_eq_left h]; exact w594416
    have w491648 : Real.log (3 * w905580) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have w308160 : 0 ≤ Real.log (3 * w905580) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul w263410 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * w905580) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
      mul_le_mul e1 w491648 w308160 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have w694113 : Θ * (Θ + 1) * (Θ ^ 2 + 2) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    have w033666 : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [w978826]; ring
    linarith
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr w404670
  have he1 : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set δ : ℝ := (sc.T)⁻¹ / (4 * m) with w930953
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [w930953, div_le_one (by positivity)]; nlinarith
  have h := w920300.w098372.w214624 (w := w) hinj h1 hR' v (w364621 v) hσ w873795 hδ hδ₁
  have w351557 : ((w364621 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [w364621]
  have w990341 : (0 : ℝ) ≤ ((w364621 v : ℝ≥0) : ℝ) := (w364621 v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + Real.log sc.T := by
    have : σ / δ = σ * (4 * m) / (sc.T)⁻¹ := by rw [w930953]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have w355694 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have w040100 : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have w153720 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have w710389 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have w662980 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 2 := by
    rw [hL]; rw [w978826] at w355694; nlinarith
  have hrange : ((w364621 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have w456038 : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have w671926 : 0 ≤ 1 + Real.log (σ / δ) := by rw [hL]; positivity
    have w475049 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (3 * Θ ^ 2)) :=
      mul_le_mul w394628 w456038 (by positivity) (by positivity)
    have w303567 : ((w364621 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤
        4 * (Θ * (20 * σ * (3 * Θ ^ 2))) :=
      mul_le_mul w351557 w475049 (by positivity) (by norm_num)
    have w824431 : 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) = 480 * Θ ^ 5 := by rw [w978826]; ring
    have w353047 : 480 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (480 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 480 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have w629055 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
      rw [le_div_iff₀ hϖ]
      have w462571 : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ (by linarith) hC
      have := mul_le_mul_of_nonneg_right w462571 hϖ.le
      linarith
    linarith
  have w032394 : ((w364621 v : ℝ≥0) : ℝ) * (m * δ) ≤ (sc.T)⁻¹ := by
    have : (m : ℝ) * δ = (sc.T)⁻¹ / 4 := by rw [w930953]; field_simp
    rw [this]; nlinarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, w032032.mono hu hrange, hd.trans w032394⟩

end w920300.Filter.w065548.w324553
