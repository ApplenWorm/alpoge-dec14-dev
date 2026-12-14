module

public import Mathlib

@[expose] public section

namespace w387988

private lemma w229394 {p : ℕ} [Fact p.Prime] {F : ℤ} (hF : (F : ZMod p) = 0) (h0 : 0 ≤ F)
    (hlt : 16 * F ≤ 5 * p) : F = 0 := by
  have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hdvd : (p : ℤ) ∣ F := (ZMod.intCast_zmod_eq_zero_iff_dvd F p).1 hF
  exact Int.eq_zero_of_dvd_of_nonneg_of_lt h0 (by linarith) hdvd

private lemma w328463 (x : ℤ) : x ^ 2 ≤ x ^ 4 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have : 0 < x ^ 2 := by positivity
    nlinarith

private lemma w007295 {p : ℕ} [Fact p.Prime] {a : ZMod p} (w350689 : a ≠ 1) (w158765 : a ≠ -1)
    (hn : ∃ n ∈ Finset.Icc 1 5, a ^ n = 1 ∨ a ^ n = -1) :
    a ^ 2 + 1 = 0 ∨ a ^ 2 + a + 1 = 0 ∨ a ^ 2 - a + 1 = 0 ∨ a ^ 4 + 1 = 0 ∨
      a ^ 4 + a ^ 3 + a ^ 2 + a + 1 = 0 ∨ a ^ 4 - a ^ 3 + a ^ 2 - a + 1 = 0 := by
  have h1 : a - 1 ≠ 0 := sub_ne_zero.2 w350689
  have h2 : a + 1 ≠ 0 := by
    intro h; exact w158765 (eq_neg_of_add_eq_zero_left h)
  obtain ⟨n, hn, h⟩ := hn
  rw [Finset.mem_Icc] at hn
  obtain ⟨hn1, w748074⟩ := hn
  interval_cases n
  · rcases h with h | h
    · exact absurd (by rw [pow_one] at h; exact h) w350689
    · exact absurd (by rw [pow_one] at h; exact h) w158765
  · rcases h with h | h
    · have : (a - 1) * (a + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h1
      · exact absurd h' h2
    · left; linear_combination h
  · rcases h with h | h
    · have : (a - 1) * (a ^ 2 + a + 1) = 0 := by linear_combination h
      exact Or.inr (Or.inl ((mul_eq_zero.1 this).resolve_left h1))
    · have : (a + 1) * (a ^ 2 - a + 1) = 0 := by linear_combination h
      exact Or.inr (Or.inr (Or.inl ((mul_eq_zero.1 this).resolve_left h2)))
  · rcases h with h | h
    · have : ((a - 1) * (a + 1)) * (a ^ 2 + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' h1
        · exact absurd h'' h2
      · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination h))))
  · rcases h with h | h
    · have : (a - 1) * (a ^ 4 + a ^ 3 + a ^ 2 + a + 1) = 0 := by linear_combination h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((mul_eq_zero.1 this).resolve_left h1)))))
    · have : (a + 1) * (a ^ 4 - a ^ 3 + a ^ 2 - a + 1) = 0 := by linear_combination h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((mul_eq_zero.1 this).resolve_left h2)))))

theorem w572557 (p : ℕ) [Fact p.Prime] (a : ZMod p) (w350689 : a ≠ 1)
    (w158765 : a ≠ -1) (hn : ∃ n ∈ Finset.Icc 1 5, a ^ n = 1 ∨ a ^ n = -1) (d d' : ℤ)
    (hd : (d : ZMod p) = a * d') (h1 : 16 * d ^ 4 ≤ p) (h2 : 16 * d' ^ 4 ≤ p) :
    d = 0 ∧ d' = 0 := by
  have hsq := w328463 d
  have w227713 := w328463 d'
  have e2 := sq_nonneg (d ^ 2 - d' ^ 2)
  have w694113 := sq_nonneg (d + d')
  have w033666 := sq_nonneg (d - d')
  rcases w007295 w350689 w158765 hn with h | h | h | h | h | h
  · have hF : (((d ^ 2 + d' ^ 2 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 2 * h
    have := w229394 hF (by positivity) (by nlinarith)
    constructor <;> nlinarith [sq_nonneg d, sq_nonneg d']
  · have hF : (((d ^ 2 + d * d' + d' ^ 2 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 2 * h
    have := w229394 hF (by nlinarith) (by nlinarith)
    constructor <;> nlinarith [sq_nonneg d, sq_nonneg d']
  · have hF : (((d ^ 2 - d * d' + d' ^ 2 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 2 * h
    have := w229394 hF (by nlinarith) (by nlinarith)
    constructor <;> nlinarith [sq_nonneg d, sq_nonneg d']
  · have hF : (((d ^ 4 + d' ^ 4 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 4 * h
    have := w229394 hF (by positivity) (by nlinarith)
    constructor <;> nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2), sq_nonneg d,
      sq_nonneg d']
  · have hF : (((d ^ 4 + d ^ 3 * d' + d ^ 2 * d' ^ 2 + d * d' ^ 3 + d' ^ 4 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 4 * h
    have hpos : 0 ≤ (d + d') ^ 2 * (d ^ 2 + d' ^ 2) := by positivity
    have := w229394 hF (by nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2)])
      (by nlinarith [sq_nonneg (d ^ 2 - d * d'), sq_nonneg (d' ^ 2 - d * d'),
        sq_nonneg (d ^ 2 + d * d'), sq_nonneg (d' ^ 2 + d * d')])
    constructor <;> nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2), sq_nonneg d, sq_nonneg d']
  · have hF : (((d ^ 4 - d ^ 3 * d' + d ^ 2 * d' ^ 2 - d * d' ^ 3 + d' ^ 4 : ℤ)) : ZMod p) = 0 := by
      push_cast; rw [hd]; linear_combination (d' : ZMod p) ^ 4 * h
    have hpos : 0 ≤ (d - d') ^ 2 * (d ^ 2 + d' ^ 2) := by positivity
    have := w229394 hF (by nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2)])
      (by nlinarith [sq_nonneg (d ^ 2 - d * d'), sq_nonneg (d' ^ 2 - d * d'),
        sq_nonneg (d ^ 2 + d * d'), sq_nonneg (d' ^ 2 + d * d')])
    constructor <;> nlinarith [sq_nonneg (d ^ 2), sq_nonneg (d' ^ 2), sq_nonneg d, sq_nonneg d']

end w387988
