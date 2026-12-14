import P.M12451
import P.M78325
import P.M15264
import P.M28769
import P.M33051
import P.M68042
import P.M29501
import P.M00409

noncomputable section
namespace w439130.w873140
open w357961 w357961.w075803 w357961.w075803.w700974 w903466 E E.w790156 E.w969710

theorem w479996 {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((w487940 2000 n : ℝ) + 1) ^ 3 ≤ t)
    (w513829 : t ^ (v533259 n * 530) ≤ J)
    (w463900 : Real.log J ≤ t) : w524132 n (v533259 n) (v533259 n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ w487940 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ w487940 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have w066881 : 2000 ≤ w487940 2000 n := le_max_right _ _
  have w778835 : (w487940 2000 n : ℝ) + 1 ≤ ((w487940 2000 n : ℝ) + 1) ^ 3 :=
      le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((w487940 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have w857491 : ∀ k ≤ v533259 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans w513829
  have w737277 : t ≤ J := by simpa using w857491 1 (by unfold v533259; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2
      (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (v533259 n * 530) ≤ J := w513829
  have w873598 : ((v533259 n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((v533259 n * 530 : ℕ) : ℝ) ≤ (v533259 n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (v533259 n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := w463900
  exact ⟨w463900, by linarith, by unfold v533259; omega, ⟨w873598, by linarith, by nlinarith⟩, hC,
    w857491 _ (by unfold v533259; omega)⟩

theorem w859533 {n K : ℕ} {J t : ℝ} (hn : 0 < n)
    (hT : 10 ^ 6 * ((w487940 2000 n : ℝ) + 1) ^ 3 ≤ t) (w513829 : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ w487940 2000 n := Nat.cast_nonneg _
  have w778835 : (1 : ℝ) ≤ ((w487940 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have w702372 : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans w513829)
  have w857491 : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem w213048 : w396141 := by
  intro hL A d hc n J t 𝔖 hn hT w513829 w578199 h𝔖 card
  have hB := w479996 hT w513829 (w859533 hn hT w513829 w578199)
  have w426652 : (20 : ℝ) ≤ t := by linarith [hB.w115822.2.1, Nat.cast_nonneg (α := ℝ) n]
  have w857491 : ∀ k ≤ v533259 n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans w513829
  have lifts := hL d hc n J t hn hT hB.w524004 w578199
  have small : 3 * w790156.v066965 t < 1 - 1 / 2 := by
    have : w790156.v066965 t ≤ (20 : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) w426652) 2
    linarith
  obtain ⟨ζ, ζ', w647818, w453731⟩ := w381021 (θ := 1 / 2) le_rfl (by norm_num)
      (by linarith [hB.w233750])
    (by linarith) small (w857491 _ (by unfold v533259; omega)) (by linarith [hB.w144903]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := w790156.w178017.w225716
      (w439130.E.w178017.w727035.w631276 w439130.E.w178017.w727035.w180942)
    (w790156.w178017.w511461 w790156.w178017.w997364)
        (w790156.w178017.w810696 w439130.E.w178017.w734501)
    w790156.w178017.w619912 w790156.w178017.w533961.w093682
    ⟨v533259 n, v533259 n * 530, 2000, J, t, hc, hB, ζ, ζ', w647818, w453731⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end w439130.w873140

end

namespace w439130.w873140
open E w969710

theorem w819447 {n : ℕ} (hn : 0 < n) : v533259 n * 530 ≤ 2 ^ 21 * n := by
  unfold v533259 w487940
  omega

theorem w724269 : w675897 := by
  intro n Q J hn hQ w513829
  have w182131 := w819447 hn
  have hK0 : 0 < v533259 n * 530 := by unfold v533259; omega
  generalize v533259 n * 530 = K at w513829 w182131 hK0 ⊢
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have w690079 : (K : ℝ) ≤ 2 ^ 21 * n := by exact_mod_cast w182131
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have three : Real.exp (100 * n ^ 2) ≤ 3 ^ (100 * n ^ 2) := by
    have e : Real.exp (100 * n ^ 2) = Real.exp 1 ^ (100 * n ^ 2) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have p1 : (1 : ℝ) ≤ 3 ^ (100 * n ^ 2) := one_le_pow₀ (by norm_num)
  have w858269 : 0 < Q * 3 ^ (100 * n ^ 2) := by positivity
  have w847787 : 0 < J := (pow_pos w858269 _).trans_le w513829
  obtain ⟨y, hy⟩ : ∃ y, Real.log J = K * y := ⟨Real.log J / K, by field_simp⟩
  have hB : Q * 3 ^ (100 * n ^ 2) ≤ Real.exp y := by
    rw [← Real.exp_log w858269, Real.exp_le_exp]
    have := Real.log_le_log (pow_pos w858269 _) w513829
    rw [Real.log_pow, hy] at this
    exact le_of_mul_le_mul_left this (by linarith)
  have w942358 : 100 * (n : ℝ) ^ 2 ≤ y := Real.exp_le_exp.1 (three.trans (le_trans (by nlinarith) hB))
  refine ⟨Real.exp y, le_trans (by nlinarith)
      hB, by rw [← Real.exp_nat_mul, ← hy, Real.exp_log w847787], ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, y = 4 * n * x := ⟨y / (4 * n), by field_simp⟩
  have w005648 : 25 * (n : ℝ) ≤ x := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * (n : ℝ) by linarith)
    nlinarith
  have x0 : 25 ≤ x := by linarith
  have taylor : x ^ 12 / (12 : ℕ).factorial ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x (by linarith) 12
  have fact : ((12 : ℕ).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  have nine : (25 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) x0 9
  have w778835 : 625 * ((n : ℝ) * n * x) ≤ x ^ 3 := by
    have : 25 * (n : ℝ) * (25 * n) ≤ x * x := mul_le_mul w005648 w005648 (by linarith) (by linarith)
    nlinarith
  have nn : 25 ≤ (n : ℝ) * n * x := by nlinarith
  have small : 7000 * x ^ 3 ≤ Real.exp x := by
    refine le_trans ?_ taylor
    rw [fact, le_div_iff₀ (by norm_num), show x ^ 12 = x ^ 9 * x ^ 3 by ring]
    have : 0 ≤ x ^ 3 := by positivity
    nlinarith
  have w803773 : 5 ≤ Real.exp (x / 2) := le_trans (by linarith) (Real.add_one_le_exp _)
  have base : 2 * Real.log J + 4 ≤ Real.exp (x / 2) * Real.exp x := by
    have h₁ : (K : ℝ) * y ≤ 2 ^ 21 * n * (4 * n * x) := by
      rw [hx]; exact mul_le_mul_of_nonneg_right w690079 (by positivity)
    have h₂ : 5 * Real.exp x ≤ Real.exp (x / 2) * Real.exp x :=
        mul_le_mul_of_nonneg_right w803773 (Real.exp_pos _).le
    rw [hy]
    nlinarith
  have w702372 : 0 ≤ 2 * Real.log J + 4 := by
    have : 0 ≤ (K : ℝ) * y := by rw [hx]; positivity
    rw [hy]; linarith
  have root : √(Real.exp y) = Real.exp (n * (x / 2)) * (Real.exp (x / 2) * Real.exp x) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_half, hx]
    congr 1
    ring
  rw [root]
  refine mul_le_mul (w803773.trans (Real.exp_le_exp.2 (by nlinarith))) (pow_le_pow_left₀ w702372 base n)
      (pow_nonneg w702372 n)
    (Real.exp_pos _).le

theorem w140807 (j : ℕ) : j ^ 2 * (j + 300) ≤ 2 ^ (15 + 3 * (j / 11)) := by
  have key : ∀ q : ℕ, (11 * q + 10) ^ 2 * (11 * q + 310) ≤ 2 ^ (15 + 3 * q) := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [show 15 + 3 * (q + 1) = 15 + 3 * q + 3 by ring, pow_add]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) (key (j / 11))

theorem w410714 : w085908 := by
  intro size height j hj
  have w911673 : 6 ≤ w564828.w100910 j := by unfold w564828.w100910; omega
  have w149138 : 64 ≤ w564828.depth j := (Nat.pow_le_pow_right (by norm_num) w911673 : 2 ^ 6 ≤
      2 ^ w564828.w100910 j)
  have w778835 : (w564828.depth j + 1) ^ 3 ≤ 2 * 2 ^ (3 * w564828.w100910 j) := by
    rw [mul_comm 3, pow_mul]
    change _ ≤ 2 * w564828.depth j ^ 3
    generalize w564828.depth j = D at w149138
    nlinarith [Nat.mul_le_mul_right (D * D) w149138, Nat.mul_le_mul_right D w149138]
  have H := height size w257939 (2 ^ 26 * (w564828.depth j + 1)) j hj (by omega) fun m hm => by
    generalize w564828.depth j = D at w149138 hm
    have sq : 1400 ≤ (D + 1) ^ 2 := by nlinarith
    have h₁ : 100 ^ 200 ≤ m :=
      calc 100 ^ 200 ≤ (2 ^ 7) ^ 200 := Nat.pow_le_pow_left (by norm_num) 200
        _ = 2 ^ (7 * 200) := (pow_mul _ _ _).symm
        _ ≤ m := (Nat.pow_le_pow_right (by norm_num) sq).trans hm
    have h₂ : 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 200 :=
      calc 3 ^ (100 * (D + 1) ^ 2) ≤ (2 ^ 2) ^ (100 * (D + 1) ^ 2) :=
            Nat.pow_le_pow_left (by norm_num) _
        _ = (2 ^ (D + 1) ^ 2) ^ 200 := by
          rw [← pow_mul, ← pow_mul, show 2 * (100 * (D + 1) ^ 2) = (D + 1) ^ 2 * 200 by ring]
        _ ≤ m ^ 200 := Nat.pow_le_pow_left hm 200
    have h₃ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 801 := by
      rw [mul_pow, ← pow_mul, show 801 = 1 + 3 * 200 + 200 from rfl, pow_add, pow_add, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
    have m1 : 0 < m := lt_of_lt_of_le (by positivity) hm
    refine (Nat.pow_le_pow_left h₃ _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right m1 ?_
    unfold v533259 w487940
    omega
  refine H.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc 2 ^ 28 * j ^ 2 * (j + 300) * (w564828.depth j + 1) ^ 2 * (2 ^ 26 * (w564828.depth j + 1))
      = 2 ^ 54 * (j ^ 2 * (j + 300)) * (w564828.depth j + 1) ^ 3 := by ring
    _ ≤ 2 ^ 54 * 2 ^ (15 + 3 * (j / 11)) * (2 * 2 ^ (3 * w564828.w100910 j)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (w140807 j)) w778835
    _ = 2 ^ (54 + (15 + 3 * (j / 11)) + (1 + 3 * w564828.w100910 j)) := by
        rw [pow_add 2 (54 + _), pow_add 2 54, pow_add 2 1, pow_one]
    _ ≤ 2 ^ (12 * j + 65) := Nat.pow_le_pow_right (by norm_num) (by unfold w564828.w100910; omega)

end w439130.w873140
