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

theorem w641148 (hH : w416668) : ∀ c' : ℕ, ∃ w269188 C₀ : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ}
    {w : w883580.w178017} {sc : w816080} {h η : ℝ} {M : ℕ} {z : ℝ} {σ : Type} {P : σ → w189047} {m : ℕ} {e : σ → ℕ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η M → m ≤ sc.n → (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) → z ≤ w743383 →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    (∀ α, ((2 ^ e α : ℕ) : ℝ) * (h * sc.T) ^ c' ≤ ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) + z ≤ sc.T / 2) ∧
      ∀ α (Q : ℕ) [NeZero Q], 2 ^ (e α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (e α + 2 * sc.n) * 2 ^ e α →
        Nonempty (w.w514595 sc Q (w858600 h η P α)) := by
  intro c'
  obtain ⟨w269188, C₀, hs⟩ := w954998 hH
  refine ⟨w269188, C₀, fun ce hce => ?_⟩
  obtain ⟨cs, hcs⟩ := hs ce hce
  refine ⟨max cs (max c' 2), ?_⟩
  intro B x w743383 Θ w sc h η M z σ P m e hx st hm hP hz he
  have hc1 : cs ≤ max cs (max c' 2) := le_max_left _ _
  have w009678 : c' ≤ max cs (max c' 2) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3 : 2 ≤ max cs (max c' 2) := le_trans (le_max_right _ _) (le_max_right _ _)
  have sup := (hcs (w := w) (U := sc.T / 4) hx (w456370.mono hx hc1 le_rfl le_rfl st) hm le_rfl).1
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w254762 : x ^ 2 ≤ sc.T := (pow_le_pow_right₀ hx hc3).trans st.w370779.w487912
  have w984379 : x ≤ sc.T / 10 := by
    by_contra H
    push_neg at H
    have h1 : sc.T / 10 * (sc.T / 10) < x * x := mul_lt_mul'' H H (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hT (show (0 : ℝ) ≤ sc.T by linarith)]
  have hn : (sc.n : ℝ) ≤ sc.T / 10 + 1 := by
    have h1 : (sc.n : ℝ) ≤ (⌈x⌉₊ : ℝ) := by exact_mod_cast st.w370779.w804391
    have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have w285456 : (100 : ℝ) ≤ Θ := st.step.ge
  have w155282 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans st.step.pow_le
  have hΘ : Θ ≤ sc.T / 100 := by
    nlinarith [mul_le_mul_of_nonneg_right w285456 (show (0 : ℝ) ≤ Θ by linarith)]
  have w796717 : w743383 ≤ sc.T / 100 := st.w183412.trans hΘ
  have w667311 := Real.log_two_gt_d9
  have w437485 := Real.log_two_lt_d9
  have w308160 : (0 : ℝ) ≤ Real.log 2 := by linarith
  have hnl : (sc.n : ℝ) * Real.log 2 ≤ (sc.T / 10 + 1) * 0.6931471808 :=
    mul_le_mul hn w437485.le w308160 (by linarith)
  have w993088 : (0 : ℝ) ≤ (sc.n : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) w308160
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans st.w370779.w712866
  have w646872 : 0 < h * sc.T := mul_pos (by linarith) (by linarith)
  have w311977 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have w251034 : (c' : ℝ) * Real.log (h * sc.T) ≤ sc.n := by
    have h1 : (c' : ℝ) ≤ ((max cs (max c' 2) : ℕ) : ℝ) := by exact_mod_cast w009678
    nlinarith [st.w731378]
  have w463900 : ∀ k : ℕ, Real.log (((2 ^ k : ℕ) : ℝ)) = k * Real.log 2 := by
    intro k
    push_cast
    rw [Real.log_pow]
  refine ⟨fun α => ?_, fun α => ?_, ?_⟩
  · have hp : (h * sc.T) ^ c' ≤ (2 : ℝ) ^ (2 * sc.n) := by
      rw [← Real.log_le_log_iff (pow_pos w646872 _) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith)
        (Nat.cast_nonneg sc.n : (0 : ℝ) ≤ sc.n)]
    push_cast
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  · obtain ⟨h1, h2⟩ := he α
    rw [w463900]
    push_cast
    nlinarith
  · intro α Q _ w146387 w376242
    obtain ⟨h1, h2⟩ := he α
    have w332728 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have hlo : Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) ≤ Real.log Q :=
      Real.log_le_log (by positivity) (by exact_mod_cast w146387)
    have hhi : Real.log Q ≤ Real.log ((2 ^ (e α + 2 * sc.n + e α) : ℕ) : ℝ) :=
      Real.log_le_log w332728 (by rw [pow_add]; exact_mod_cast w376242)
    rw [w463900] at hlo hhi
    push_cast at hlo hhi
    exact (sup (P α) (hP α)).1 Q (by nlinarith) (by nlinarith)

end w920300.v468098.w167928.w698158
