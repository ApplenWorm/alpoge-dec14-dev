module
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580.Field.v690086.w076393

theorem w602340 (X : ℕ → ℝ) (hX : ∀ n, 1 ≤ X n) (hmono : Monotone X) :
    ∃ e : ℕ → ℕ, Monotone e ∧ ∀ n, X n ≤ 2 ^ e n ∧ (2 : ℝ) ^ e n ≤ 4 * X n := by
  refine ⟨fun n => Nat.clog 2 ⌈X n⌉₊, fun i j h => Nat.clog_mono_right 2 (Nat.ceil_mono (hmono h)),
    fun n => ⟨?_, ?_⟩⟩
  · calc X n ≤ (⌈X n⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((2 ^ Nat.clog 2 ⌈X n⌉₊ : ℕ) : ℝ) := by exact_mod_cast Nat.le_pow_clog (by norm_num) _
      _ = 2 ^ Nat.clog 2 ⌈X n⌉₊ := by push_cast; ring
  · have h0 := hX n
    have hc : (⌈X n⌉₊ : ℝ) < X n + 1 := Nat.ceil_lt_add_one (by linarith)
    rcases Nat.lt_or_ge 1 ⌈X n⌉₊ with h1 | h1
    · have h2 : 2 ^ (Nat.clog 2 ⌈X n⌉₊ - 1) < ⌈X n⌉₊ := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
      have hpos : 0 < Nat.clog 2 ⌈X n⌉₊ := Nat.clog_pos (by norm_num) h1
      have h3 : 2 ^ Nat.clog 2 ⌈X n⌉₊ = 2 * 2 ^ (Nat.clog 2 ⌈X n⌉₊ - 1) := by
        rw [← pow_succ']; congr 1; omega
      have h5 : ((2 ^ (Nat.clog 2 ⌈X n⌉₊ - 1) : ℕ) : ℝ) < ⌈X n⌉₊ := by exact_mod_cast h2
      have h4 : ((2 ^ Nat.clog 2 ⌈X n⌉₊ : ℕ) : ℝ) < 2 * (⌈X n⌉₊ : ℝ) := by
        rw [h3]; push_cast at h5 ⊢; linarith
      push_cast at h4
      linarith
    · have : Nat.clog 2 ⌈X n⌉₊ = 0 := Nat.clog_of_right_le_one h1 2
      show (2 : ℝ) ^ Nat.clog 2 ⌈X n⌉₊ ≤ 4 * X n
      rw [this]; norm_num; linarith

end w883580.Field.v690086.w076393
