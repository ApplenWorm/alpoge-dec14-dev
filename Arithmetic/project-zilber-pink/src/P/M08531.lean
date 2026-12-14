import Mathlib
import P.M68118
import P.M74862
import P.M73401
import P.M49429
import P.M23739

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace w733392.w556726.w080870

open w733392.w556726

theorem w089880 (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (x : ℝ) (hx : x ≤ 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23) :
    x ≤ Real.exp (A.w687699 ℓ) := by
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have h0 : (0 : ℝ) ≤ (ℓ : ℝ) := by linarith
  have h := Real.pow_div_factorial_le_exp (A.w687699 ℓ) (by unfold A.w687699; positivity) 20
  have hf : ((Nat.factorial 20 : ℕ) : ℝ) = 2432902008176640000 := by
    norm_num [Nat.factorial]
  rw [hf, A.w687699] at h
  have w299581 : (46000 : ℝ) ^ 17 ≤ (ℓ : ℝ) ^ 17 := pow_le_pow_left₀ (by norm_num) hL 17
  have h23 : 0 ≤ (ℓ : ℝ) ^ 23 := by positivity
  have e : ((ℓ : ℝ) ^ 2) ^ 20 = (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 := by ring
  rw [e] at h
  have : 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 ≤ (ℓ : ℝ) ^ 23 * (ℓ : ℝ) ^ 17 / 2432902008176640000 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left w299581 h23
    nlinarith
  unfold A.w687699
  linarith

theorem w850281 (ℓ n1 : ℕ) (hℓ : 46000 ≤ ℓ) (hlo : 2 * A.w687699 ℓ * w445784 ℓ / A.w545725 ℓ ≤ n1)
    (hhi : (n1 : ℝ) ≤ 3 * A.w687699 ℓ * w445784 ℓ / A.w545725 ℓ) :
    5 * ((2 * w445784 ℓ : ℕ) : ℝ) * (24 * n1 * A.v874003 ℓ + 12 * (A.w064955 ℓ + n1 * A.v874003 ℓ *
      Real.exp (Real.pi * n1 * A.w545725 ℓ)) / Real.sinh (Real.pi * n1 * A.w545725 ℓ)) +
      4 * A.w064955 ℓ * A.v153280 ℓ ^ (2 * w445784 ℓ) ≤ Real.exp (-(14 / 10 * A.w687699 ℓ * w445784 ℓ)) := by
  have w848464 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [w509452 ℓ w848464] at hhi
  have hY : 0 < A.w545725 ℓ := by unfold A.w545725; positivity
  set q := A.w687699 ℓ * w445784 ℓ with hq
  have w221290 : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := w014013 ℓ
  have w190203 : 0 ≤ q := by rw [w221290]; positivity
  have w413372 : 2 * q ≤ n1 * A.w545725 ℓ := by
    have := (div_le_iff₀ hY).mp hlo
    rw [hq]; linarith
  set x := Real.pi * n1 * A.w545725 ℓ with hx
  have hx2 : 2 * Real.pi * q ≤ x := by
    rw [hx, mul_assoc]
    nlinarith [Real.pi_pos]
  have w094685 : 1 ≤ q := by
    rw [w221290]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hx1 : 1 ≤ x := by nlinarith [Real.pi_gt_three]
  have hex : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hS : Real.exp x / 4 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hS0 : 0 < Real.sinh x := by linarith [Real.exp_pos x]
  have w143865 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hε : A.v874003 ℓ = Real.exp (-(3 * q)) := by rw [A.v874003, hq]; ring_nf
  have w262441 : A.w064955 ℓ * Real.exp (-x) ≤ Real.exp (-(3 * q)) := by
    rw [A.w064955, ← Real.exp_add, Real.exp_le_exp, ← hq]
    nlinarith [Real.pi_gt_three]
  have w400209 : 24 * n1 * A.v874003 ℓ + 12 * (A.w064955 ℓ + n1 * A.v874003 ℓ * Real.exp x) / Real.sinh x ≤
      (72 * n1 + 48) * Real.exp (-(3 * q)) := by
    have hinv : 1 / Real.sinh x ≤ 4 * Real.exp (-x) := by
      rw [div_le_iff₀ hS0, Real.exp_neg]
      have : Real.exp x * (Real.exp x)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_pos x).ne'
      nlinarith [Real.exp_pos x, inv_pos.mpr (Real.exp_pos x)]
    have hnum : 0 ≤ 12 * (A.w064955 ℓ + n1 * A.v874003 ℓ * Real.exp x) := by
      have : 0 < A.w064955 ℓ := Real.exp_pos _
      have : 0 < A.v874003 ℓ := Real.exp_pos _
      positivity
    have h1 : 12 * (A.w064955 ℓ + n1 * A.v874003 ℓ * Real.exp x) / Real.sinh x ≤
        12 * (A.w064955 ℓ + n1 * A.v874003 ℓ * Real.exp x) * (4 * Real.exp (-x)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv hnum
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have e : 12 * (A.w064955 ℓ + n1 * A.v874003 ℓ * Real.exp x) * (4 * Real.exp (-x)) =
        48 * (A.w064955 ℓ * Real.exp (-x)) + 48 * n1 * A.v874003 ℓ * (Real.exp x * Real.exp (-x)) := by ring
    rw [e, h2] at h1
    rw [hε] at h1 ⊢
    nlinarith [Real.exp_pos (-(3 * q))]
  have hMr : A.w064955 ℓ * A.v153280 ℓ ^ (2 * w445784 ℓ) = Real.exp (-(15 / 10 * q)) := by
    rw [A.w064955, A.v153280, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    rw [hq]
    push_cast
    ring
  set X := Real.exp (-(14 / 10 * A.w687699 ℓ * w445784 ℓ)) with hX
  have w966046 : 0 < X := Real.exp_pos _
  have w694113 : Real.exp (-(3 * q)) = X * Real.exp (-(16 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have w117542 : Real.exp (-(15 / 10 * q)) = X * Real.exp (-(1 / 10 * q)) := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hq]; ring
  have hT : ((w445784 ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [w445784, w407988]; push_cast; ring
  have s1 : Real.exp (-(1 / 10 * q)) ≤ 1 / 8 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 / 10 * q)
    rw [w221290] at this ⊢
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    norm_num
    nlinarith
  have s2 : 10 * ((w445784 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q)) ≤ 1 / 2 := by
    have w423175 := Real.quadratic_le_exp_of_nonneg w190203
    have w051004 : Real.exp q ≤ Real.exp (16 / 10 * q) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have w724196 : 10 * ((w445784 ℓ : ℕ) : ℝ) * (72 * n1 + 48) ≤ 1 / 2 * (q ^ 2 / 2) := by
      rw [hT, w221290]
      have h23 : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
      have hn : 72 * (n1 : ℝ) + 48 ≤ 43200048 * (ℓ : ℝ) ^ 23 := by nlinarith
      have w004267 : (46000 : ℝ) ^ 9 ≤ (ℓ : ℝ) ^ 9 := pow_le_pow_left₀ (by norm_num) hL 9
      have w809874 : 0 ≤ (ℓ : ℝ) ^ 28 := by positivity
      have w899229 : 0 ≤ (ℓ : ℝ) ^ 51 := by positivity
      calc 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (72 * n1 + 48)
          ≤ 10 * (2 * 10 ^ 5 * (ℓ : ℝ) ^ 28) * (43200048 * (ℓ : ℝ) ^ 23) :=
            mul_le_mul_of_nonneg_left hn (by positivity)
        _ = 86400096 * 10 ^ 6 * (ℓ : ℝ) ^ 51 := by ring
        _ ≤ 10 ^ 10 * 46000 ^ 9 * (ℓ : ℝ) ^ 51 :=
            mul_le_mul_of_nonneg_right (by norm_num) w899229
        _ = 10 ^ 10 * ((ℓ : ℝ) ^ 51 * 46000 ^ 9) := by ring
        _ ≤ 10 ^ 10 * ((ℓ : ℝ) ^ 51 * (ℓ : ℝ) ^ 9) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w004267 w899229) (by norm_num)
        _ = 1 / 2 * ((2 * 10 ^ 5 * (ℓ : ℝ) ^ 30) ^ 2 / 2) := by ring
    linarith
  have w536135 : ((2 * w445784 ℓ : ℕ) : ℝ) = 2 * ((w445784 ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [w536135, mul_assoc 4, hMr, w117542]
  have w735590 : 0 ≤ ((w445784 ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlhs : 5 * (2 * ((w445784 ℓ : ℕ) : ℝ)) *
      (24 * n1 * A.v874003 ℓ + 12 * (A.w064955 ℓ + n1 * A.v874003 ℓ * Real.exp x) / Real.sinh x) ≤
      X * (10 * ((w445784 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
    calc 5 * (2 * ((w445784 ℓ : ℕ) : ℝ)) *
          (24 * n1 * A.v874003 ℓ + 12 * (A.w064955 ℓ + n1 * A.v874003 ℓ * Real.exp x) / Real.sinh x)
        ≤ 5 * (2 * ((w445784 ℓ : ℕ) : ℝ)) * ((72 * n1 + 48) * Real.exp (-(3 * q))) :=
          mul_le_mul_of_nonneg_left w400209 (by positivity)
      _ = X * (10 * ((w445784 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) := by
          rw [w694113]; ring
  have : X * (10 * ((w445784 ℓ : ℕ) : ℝ) * (72 * n1 + 48) * Real.exp (-(16 / 10 * q))) +
      4 * (X * Real.exp (-(1 / 10 * q))) ≤ X := by
    have a := mul_le_mul_of_nonneg_left s2 w966046.le
    have b := mul_le_mul_of_nonneg_left s1 w966046.le
    linarith
  linarith

theorem w494369 (h1s : A.w771482) (w477685 : A.w312113) (h3f : A.w371817) : A.w439083 := by
  intro l Λ ℓ K1 _ _ ι l1 r H n1 hodd hlo hhi F w795580 w639332 hg t s ht hs
  have hℓ := H.w006114
  have w848464 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  obtain ⟨hdt, hds, hper, w700477⟩ := h3f l Λ ℓ K1 ι l1 r H F w795580 w639332
  have w722820 : 1 ≤ A.w545725 ℓ := by
    unfold A.w545725
    exact one_le_pow₀ (by linarith)
  have w888618 := hlo
  rw [w969085 ℓ w848464] at w888618
  have w168975 := hhi
  rw [w509452 ℓ w848464] at w168975
  have hn1 : (1 : ℝ) ≤ n1 := by
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by linarith)
    nlinarith
  have w750563 : 1 / (n1 : ℝ) ≤ A.w545725 ℓ := by
    have : 1 / (n1 : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn1
    linarith
  have w942115 : 0 < A.v153280 ℓ := Real.exp_pos _
  have w227885 : A.v153280 ℓ ≤ 1 / (n1 : ℝ) := by
    have h := w089880 ℓ hℓ n1 w168975
    rw [A.v153280, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) h
  have hrr1 : A.v153280 ℓ ≤ 1 / 2 := by
    rw [A.v153280]
    have hr1 : 1 ≤ A.w687699 ℓ := by
      unfold A.w687699
      exact one_le_pow₀ (by linarith)
    have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h3 : Real.exp (-A.w687699 ℓ) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h4 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num
      exact h2
    linarith
  have hε0 : 0 ≤ A.v874003 ℓ := (Real.exp_pos _).le
  have hx0 : 0 < Real.pi * n1 * A.w545725 ℓ := by
    have := Real.pi_pos
    positivity
  have w400209 : 0 ≤ 24 * n1 * A.v874003 ℓ + 12 * (A.w064955 ℓ + n1 * A.v874003 ℓ *
      Real.exp (Real.pi * n1 * A.w545725 ℓ)) / Real.sinh (Real.pi * n1 * A.w545725 ℓ) := by
    have hS := Real.sinh_pos_iff.mpr hx0
    have hM : 0 < A.w064955 ℓ := Real.exp_pos _
    apply add_nonneg (by positivity)
    apply div_nonneg _ hS.le
    positivity
  have w586911 : ∀ k : ℕ, k < 2 * w445784 ℓ → ∀ t' : ℂ, |t'.im| ≤ 1 / (n1 : ℝ) →
      ‖A.w825127 Λ ℓ F t' ((A.v153280 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
        ((2 * w445784 ℓ : ℕ) : ℂ)))‖ ≤
      24 * n1 * A.v874003 ℓ + 12 * (A.w064955 ℓ + n1 * A.v874003 ℓ * Real.exp (Real.pi * n1 * A.w545725 ℓ)) /
        Real.sinh (Real.pi * n1 * A.w545725 ℓ) := by
    intro k hk t' ht'
    have hsk := w718484 ℓ (2 * w445784 ℓ) k
    exact h1s (fun t => A.w825127 Λ ℓ F t ((A.v153280 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) *
      Complex.I * (k : ℂ) / ((2 * w445784 ℓ : ℕ) : ℂ)))) (A.w545725 ℓ) (A.w064955 ℓ) (A.v874003 ℓ) n1 hodd w750563 hε0
      (hdt _ hsk) (fun t _ => hper t _) (fun t ht => w700477 t _ ht hsk)
      (fun j hj => hg j hj k hk) t' ht'
  have w632215 : |t.im| ≤ 1 / (n1 : ℝ) := (Complex.abs_im_le_norm t).trans (ht.trans w227885)
  have htY : |t.im| ≤ A.w545725 ℓ := w632215.trans w750563
  have w404670 : 0 < 2 * w445784 ℓ := by unfold w445784 w407988; positivity
  have w651658 := w477685 (fun s => A.w825127 Λ ℓ F t s) (A.w064955 ℓ) _ (A.v153280 ℓ) (2 * w445784 ℓ) w404670 w942115 hrr1 w400209
    (hds t htY) (fun s hs => w700477 t s htY hs) (fun j hj => w586911 j hj t w632215) s hs
  exact w651658.trans (w850281 ℓ n1 hℓ hlo hhi)

theorem w007535 (h3f : A.w371817) : A.w439083 :=
  w494369 w733392.w556726.w592416 w733392.w556726.w310436 h3f

end w733392.w556726.w080870
