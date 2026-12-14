import P.M20832

noncomputable section
namespace w439130.w906888.w735106
open MvPolynomial
open w439130.E.w735106 (w147868 w582906 w455204 w927159 w885182 w029735 w232697 w110935)

namespace w606897

theorem w333439 (n k : ℕ) : (w582906 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [w582906]

theorem w002612 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    w927159 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold w927159
  rw [Nat.ceil_le, w333439]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem w013660 (k : ℕ) (hk : 1 ≤ k) : 0 < w455204 k ∧ w455204 k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w911673 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold w455204
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem w557314 (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (w582906 n k : ℝ) ∧ 1 / (w582906 n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w376869 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [w333439]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) w376869⟩

theorem w681934 (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ w885182 k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [w885182, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem w642834 (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / w885182 k ∧ a / w885182 k ≤ 1 / 4 := by
  have h4 := w681934 k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem w353753 (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ w029735 n k ∧ w029735 n k ≤ 1 / 4 := by
  have := w013660 k hk
  have := w557314 n k hk
  exact w642834 k hk (by linarith) (by linarith)

theorem w585878 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * w029735 n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w156710 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * w029735 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold w029735 w455204 w885182
    rw [w333439]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := w642834 k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity) (by linarith)
  simpa [w885182] using this.2

theorem w231793 {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (w927159 n k τ l : ℝ) * w029735 n k ∧ (w927159 n k τ l : ℝ) * w029735 n k ≤ 1 / 4 := by
  have ht := w353753 n k hk
  have hκ : (w927159 n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast w002612 n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (w927159 n k τ l : ℝ) * w029735 n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * w029735 n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := w585878 n k hk hnk

theorem w440824 {ι : Type} (w : ι → ℕ) (i : ι) : w110935 w (X i : MvPolynomial ι ℤ) = w i := by
  simp [w110935, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end w606897

open w606897 in
theorem w067748 : w399559 := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := w353753 n k hk
  have he := w013660 k hk
  have hr := w557314 n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, w002612 n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact w231793 n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [w716883, w232697, w699046, w440824] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [w681934 k hk])
      · simpa [one_div] using w231793 n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using w642834 k hk (a := 1 / 4 + w455204 k) (by linarith) (by linarith)
      · simpa [one_div] using w642834 k hk (a := 1 / (w582906 n k : ℝ) + 2 * w455204 k) (by linarith) (by linarith)
  · simp [w716883, w232697, w147868, w699046, w440824]

end w439130.w906888.w735106
