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

theorem w418667 {X : ℝ} (hX : 1 ≤ X) : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * X := by
  classical
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · rw [pow_zero]
    linarith
  · have hlt : ¬ X ≤ (2 : ℝ) ^ j := Nat.find_min hex (by omega)
    push_neg at hlt
    rw [pow_succ]
    linarith

theorem v761929 : ∀ c' : ℕ, ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {sc : w816080} {h η : ℝ}
    {M : ℕ} {z : ℝ} {σ : Type} [Fintype σ] {P : σ → w189047} {m N : ℕ} {e : σ → ℕ}
    (hh : 0 < h) (hη : 0 < η) (w018422 : η ≤ 1 / 50), 1 ≤ x → w456370 ce c c' B x w743383 Θ sc h η M → m ≤ sc.n →
    (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) → (Fintype.card σ : ℝ) ≤ Θ →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    Θ ^ 20 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) →
    ∃ Ω : σ → ℕ, w920300.Frame c' sc (w920300.w502244.w763012.w827927 hh hη w018422 0 (w771498.w355499 η)) Θ z N (w858600 h η P) (fun α => 2 ^ e α) Ω := by
  intro c'
  refine ⟨0, fun ce _ => ⟨c', ?_⟩⟩
  intro B x w743383 Θ sc h η M z σ _ P m N e hh hη w018422 hx hs hm hP hcard he hN hN'
  have w180309 : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
      by_contra w713276
      rw [Finset.not_nonempty_iff_eq_empty] at w713276
      have h1 := sc.ω.w654244
      rw [w713276, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P₀ hP₀
    exact h7.trans (sc.w694196 P₀ hP₀).2
  have w597482 : 0 < sc.Y := by linarith
  have w146394 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le w597482]
    have := Real.exp_one_lt_d9
    linarith
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans hs.w370779.w712866
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w570767 : 0 ≤ Real.log h := Real.log_nonneg w420040
  have w646872 : Real.log (h * sc.T) = Real.log h + Real.log sc.T :=
    Real.log_mul (by positivity) (by positivity)
  have hch : (c' : ℝ) * Real.log (h * sc.T) ≤ sc.n := hs.w731378
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
  have hc0 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have w981415 : (sc.n : ℝ) ≤ sc.n * Real.log sc.Y := by nlinarith
  obtain ⟨k, w578897, w053627⟩ := w418667 (one_le_pow₀ w857782 : (1 : ℝ) ≤ sc.T ^ c')
  have w462571 : ∀ α, sc.Y ^ (3 * sc.n) ≤ (2 : ℝ) ^ e α := by
    intro α
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [(he α).1]
  have htwo : 2 * sc.T ^ c' ≤ sc.Y ^ (3 * sc.n) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  have w593438 : ∀ α, k ≤ e α := fun α =>
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((w053627.trans htwo).trans (w462571 α))
  have hsplit : ∀ α, ((2 ^ e α : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (e α - k) : ℕ) : ℝ) := by
    intro α
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' (w593438 α)]
  have hβ : (w920300.w502244.w763012.w827927 hh hη w018422 0 (w771498.w355499 η)).β = h := by
    simp [w920300.w502244.w763012.w827927]
  refine ⟨fun α => 2 ^ (e α - k), hcard, hN, hN', fun α => (w920300.w502244.w763012.w489515 (P α) (hP α) hh hη w018422).2.2.1,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · beta_reduce
    rw [hβ]
    have hq : sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ sc.Y ^ (3 * sc.n) := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      nlinarith
    push_cast
    exact hq.trans (w462571 α)
  · beta_reduce
    push_cast
    rw [Real.log_pow]
    exact (he α).2
  · exact pow_dvd_pow 2 (Nat.sub_le _ _)
  · beta_reduce
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right w578897 (by positivity)
  · beta_reduce
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right w053627 (by positivity)

end w920300.v468098.w167928.w698158
