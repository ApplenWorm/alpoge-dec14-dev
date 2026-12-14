import P.M67267

noncomputable section
namespace w439130.v861911.w428741

namespace w317078

theorem w076135 {x : ℝ} (hx : 1 ≤ x) {m R : ℕ} (hm : m ≤ R) :
    (m.factorial • x ^ m : ℝ) ≤ (R ^ R : ℕ) * x ^ R := by
  rw [nsmul_eq_mul]
  have h1 : (m.factorial : ℝ) ≤ (R ^ R : ℕ) := by
    rcases Nat.eq_zero_or_pos R with hR | hR
    · subst hR
      obtain rfl : m = 0 := by omega
      simp
    · exact_mod_cast (Nat.factorial_le_pow m).trans
        ((Nat.pow_le_pow_left hm m).trans (Nat.pow_le_pow_right hR hm))
  have h2 : x ^ m ≤ x ^ R := pow_le_pow_right₀ hx hm
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem w499242 {n : ℕ} {B : ℝ} (hn : 1 ≤ n) (hB : 1 ≤ B) :
    (1 : ℝ) ≤ (w492694 n : ℝ) * B ^ n := by
  have h : (1 : ℝ) ≤ w492694 n := by
    have : 1 ≤ w492694 n := by
      unfold w492694
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))
    exact_mod_cast this
  exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ hB)

end w317078

open w317078 in
theorem w583738 : w317078 := by
  intro w561585 w797388 w116390 F _ v r n f j B hn hB w795580 hcoeff m w581994 w270753 hm
  have hA : (1 : ℝ) ≤ (w492694 n : ℝ) * B ^ n := w499242 hn hB
  refine ⟨?_, fun hna w221627 => ?_⟩
  · set x : ℝ := ((n + 1) ^ r * ((w492694 n : ℝ) * B ^ n)) ^ (r * w177551 r n) with w099048
    have hx : 1 ≤ x := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hA)
    have w023342 : ∀ i k, v ((w062603 f j (w177551 r n) (w036954 r n)).submatrix w581994 w270753 i k) ≤ x :=
      fun i k => w561585 F v r n f j _ hA w795580 hcoeff _ _
    have w557112 := Matrix.det_le w023342
    rw [Fintype.card_fin] at w557112
    refine w557112.trans ((w076135 hx hm).trans (le_of_eq ?_))
    simp only [w099048, w086699, w664125]
    push_cast
    rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← mul_assoc, ← mul_assoc]
    ring
  · set y : ℝ := (B ^ n) ^ (r * w177551 r n) with w198322
    have w109975 : (1 : ℝ) ≤ B ^ n := one_le_pow₀ hB
    have hy : 1 ≤ y := one_le_pow₀ w109975
    have w023342 : ∀ i k, v ((w062603 f j (w177551 r n) (w036954 r n)).submatrix w581994 w270753 i k) ≤ y :=
      fun i k => w797388 F v r n f j _ hna w109975 w221627 _ _
    refine (w116390 F v m _ y hna hy w023342).trans ((pow_le_pow_right₀ hy hm).trans (le_of_eq ?_))
    simp only [w198322, w664125, ← pow_mul]
    ring_nf

end w439130.v861911.w428741
