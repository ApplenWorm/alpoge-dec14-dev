import Mathlib
import P.M75648

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w920401.L

open Set

variable {φ : ℕ → ℝ → ℝ} {lam : ℝ}

theorem small (hd : ∀ i, ∀ t ∈ Ioo (-lam) lam, HasDerivAt (φ i) (φ (i + 1) t) t)
    (h0 : ∀ t ∈ Ioo (-lam) lam, |φ 0 t| ≤ 1) (i : ℕ) : ∀ a l : ℝ, 0 < l → -lam < a → a + l < lam →
      ∃ t ∈ Icc a (a + l), |φ i t| * l ^ i ≤ 2 ^ ((i + 1) ^ 2) := by
  induction i with
  | zero => exact fun a l h1 h2 h3 => ⟨a, ⟨le_rfl, by linarith⟩, by
      simpa using (h0 a ⟨h2, by linarith⟩).trans one_le_two⟩
  | succ i ih =>
    intro a l h1 h2 h3
    obtain ⟨s, ⟨s1, s2⟩, hs⟩ := ih a (l / 4) (by linarith) h2 (by linarith)
    obtain ⟨u, ⟨u1, w780697⟩, hu⟩ := ih (a + 3 * l / 4) (l / 4) (by linarith) (by linarith) (by linarith)
    obtain ⟨t, ⟨t1, t2⟩, ht⟩ := exists_hasDerivAt_eq_slope (φ i) (φ (i + 1)) (by linarith : s < u)
      (fun x hx => (hd i x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
      fun x hx => hd i x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨t, ⟨by linarith, by linarith⟩, ?_⟩
    have h4 : |φ (i + 1) t| * (l / 4) ≤ |φ i u| + |φ i s| := by
      refine le_trans ?_ (abs_sub _ _)
      rw [← (eq_div_iff (by linarith)).1 ht, abs_mul, abs_of_pos (by linarith : 0 < u - s)]
      gcongr
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (l / 4) ^ i)
    rw [mul_assoc, ← pow_succ', div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h5
    refine h5.trans ((mul_le_mul_of_nonneg_right (c := 2 * 2 ^ ((i + 1) ^ 2)) (by linarith)
      (by positivity)).trans_eq ?_)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ', ← pow_add]
    congr 1
    ring

theorem top (w702372 : 0 < lam) (l1 : lam ≤ 1) (hd : ∀ i, ∀ t ∈ Ioo (-lam) lam, HasDerivAt (φ i) (φ (i + 1) t) t)
    (h0 : ∀ t ∈ Ioo (-lam) lam, |φ 0 t| ≤ 1) {n : ℕ} (h : ∀ t ∈ Ioo (-lam) lam, -1 ≤ φ (n + 1) t) {t : ℝ}
    (ht : |t| ≤ lam / 2) : |φ n t| * lam ^ n ≤ 2 ^ ((n + 2) ^ 2) := by
  obtain ⟨s, ⟨s1, s2⟩, hs⟩ := small hd h0 n (-(3 * lam / 4)) (lam / 4) (by linarith) (by linarith) (by linarith)
  obtain ⟨u, ⟨u1, w780697⟩, hu⟩ := small hd h0 n (lam / 2) (lam / 4) (by linarith) (by linarith) (by linarith)
  rw [abs_le] at ht
  have h1 := (convex_Ioo (-lam) lam).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hd n x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd n x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx => (hd n x (interior_subset hx)).deriv ▸ h x (interior_subset hx)
  have h2 := h1 s ⟨by linarith, by linarith⟩ t ⟨by linarith, by linarith⟩ (by linarith)
  have h3 := h1 t ⟨by linarith, by linarith⟩ u ⟨by linarith, by linarith⟩ (by linarith)
  have h4 : |φ n t| ≤ |φ n s| + |φ n u| + 2 := abs_le.2 ⟨by linarith [neg_abs_le (φ n s), abs_nonneg (φ n u)],
    by linarith [le_abs_self (φ n u), abs_nonneg (φ n s)]⟩
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
    ← pow_add] at hs hu
  rw [show (n + 2) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 by ring, pow_add _ _ 3]
  linarith [mul_le_mul_of_nonneg_right h4 (pow_pos w702372 n).le, pow_le_one₀ w702372.le l1 (n := n),
    one_le_pow₀ (one_le_two (α := ℝ)) (n := (n + 1) ^ 2 + 2 * n)]

theorem w047169 : w879881 := by
  intro κ φ lam w702372 l1 hd h0 h t ht
  have hi : ∀ {s}, |s| ≤ lam / 2 → s ∈ Ioo (-lam) lam := fun h => abs_lt.1 (by linarith)
  have h1 : ∀ j i, i + j = κ + 1 → ∀ t, |t| ≤ lam / 2 → |φ i t| * lam ^ i ≤ 2 ^ ((κ + 3) ^ 2 + j) := fun j => by
    induction j with
    | zero =>
      rintro _ rfl t ht
      exact h.elim (fun h => top w702372 l1 hd h0 h ht) fun h => abs_neg (φ _ t) ▸ top (φ := fun i t => -φ i t) w702372 l1
        (fun i t ht => (hd i t ht).neg) (fun t ht => (abs_neg _).trans_le (h0 t ht))
        (fun t ht => neg_le_neg (h t ht)) ht
    | succ j ih =>
      intro i e t ht
      obtain ⟨s, ⟨s1, s2⟩, hs⟩ := small hd h0 i (-(lam / 2)) lam w702372 (by linarith) (by linarith)
      have h2 : |φ i t - φ i s| ≤ _ * |t - s| := (convex_Icc (-(lam / 2)) (lam / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx => (hd i x (hi (abs_le.2 hx))).hasDerivWithinAt) (fun x hx => (le_div_iff₀ (pow_pos w702372 _)).2
          (ih (i + 1) (by omega) x (abs_le.2 hx))) ⟨s1, by linarith⟩ (abs_le.1 ht)
      replace h2 := h2.trans (mul_le_mul_of_nonneg_left (c := lam) (abs_le.2
        ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩) (by positivity))
      rw [pow_succ lam, ← div_div, div_mul_cancel₀ _ w702372.ne', le_div_iff₀ (pow_pos w702372 _)] at h2
      have h3 := hs.trans (pow_le_pow_right₀ one_le_two
        ((Nat.pow_le_pow_left (by omega : i + 1 ≤ κ + 3) 2).trans (Nat.le_add_right _ j)))
      rw [← add_assoc, pow_succ]
      linarith [mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub (φ i t) (φ i s)) (pow_pos w702372 i).le]
  have h2 : ∀ t, |t| ≤ lam / 2 → ∀ i ≤ κ + 1, |φ i t| * lam ^ i ≤ 2 ^ ((κ + 5) ^ 2) := fun t ht i hi =>
    (h1 (κ + 1 - i) i (by omega) t ht).trans (pow_le_pow_right₀ one_le_two (by
      rw [show (κ + 5) ^ 2 = (κ + 3) ^ 2 + (4 * κ + 16) by ring]; omega))
  have h3 : ∀ k : ℕ, ∀ s ∈ Ioo (-lam) lam, HasDerivAt (fun s => ∑ i ∈ Finset.range (k + 1),
      φ i s * (-s) ^ i / i.factorial) (φ (k + 1) s * (-s) ^ k / k.factorial) s := fun k s hs => by
    induction k with
    | zero => simpa using hd 0 s hs
    | succ k ih =>
      simp only [Finset.sum_range_succ _ (k + 1)]
      refine (ih.fun_add (((hd _ s hs).fun_mul ((hasDerivAt_neg s).fun_pow _)).div_const _)).congr_deriv ?_
      rw [Nat.factorial_succ k, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
  refine ⟨h2 t ht, ?_⟩
  have h4 := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 2 ^ ((κ + 5) ^ 2) / lam ^ (κ + 1) * |t| ^ κ)
    (fun x hx => (h3 κ x (hi ((abs_le.2 hx).trans ht))).hasDerivWithinAt) (fun x hx => by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, Nat.abs_cast]
      exact (div_le_self (by positivity) (by exact_mod_cast κ.factorial_pos)).trans (mul_le_mul
        ((le_div_iff₀ (pow_pos w702372 _)).2 (h2 x ((abs_le.2 hx).trans ht) _ le_rfl))
        (pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hx) κ) (by positivity) (by positivity)))
    (abs_le.1 le_rfl) (abs_le.1 (abs_zero.trans_le (abs_nonneg t)))
  rw [Finset.sum_range_succ' (fun i => φ i 0 * _ / _)] at h4
  convert h4 using 1
  · simp
  · rw [zero_sub, norm_neg, Real.norm_eq_abs, div_pow, pow_succ |t|]; ring

end w920401.L
