module
public import P.M23309

@[expose] public section

noncomputable section
namespace w439130.v896959

theorem w859023 {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s) (hw : 1 ≤ w) (hy : 0 ≤ y)
    (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y) (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) + 22 * w * y ≤
      T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have w221939 : s ≤ s * w := le_mul_of_one_le_right hs hw
  have w763331 : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) w763331)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hS (show 0 ≤ 3 * s + 1 by positivity)
  have h4 : y ≤ w * y := le_mul_of_one_le_left hy hw
  have h5 := mul_le_mul_of_nonneg_left h4 hs
  have w911673 : 0 ≤ s * y := mul_nonneg hs hy
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) + 22 * w * y ≤
      (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by nlinarith
  have w958299 : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  have h7 : 22 * w * y ≤ d * T * (22 * w * y) := le_mul_of_one_le_left (by positivity) w958299
  have w376869 := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)
  nlinarith

theorem w953939 {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ) (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G)
    (hS0 : 0 ≤ S) (ho : 0 ≤ o) (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o)
    (hN : d * (h - o) ≤ N) : d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have w227239 : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have w826431 : 0 ≤ d * κ := by positivity
  have w093538 : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    have := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G)
  have h2 := mul_le_mul_of_nonneg_left hS h0
  have h3 : d * h - h / 8 ≤ N := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ G)
  have h5 : μ ≤ 9 / 8 * h := by nlinarith
  have w911673 := mul_le_mul_of_nonneg_left h5 w826431
  have h7 : 8 * (d * κ) ≤ G := by nlinarith
  have w376869 := mul_le_mul_of_nonneg_left h7 h0
  have w004267 := mul_le_mul_of_nonneg_left w093538 h0
  have w754179 := mul_nonneg h0 hS0
  nlinarith

theorem w094071 {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 7 * d * ∑ i ∈ Finset.range j, w354531 d κ (i + 1) ≤ w354531 d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : w354531 d κ (j + 1 + 1) = 8 * d * w354531 d κ (j + 1) := by unfold w354531; ring
    have := Nat.le_mul_of_pos_left (w354531 d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem w131521 {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : w354531 d κ i ≤ w354531 d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem w948605 {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 8 * d * (κ + 1) ≤ w354531 d κ (j + 1) := by
  have := w131521 hd κ (show 1 ≤ j + 1 by omega)
  rwa [w354531, pow_one] at this

theorem w839044 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ w500368 d r s l m κ ∧ 50 * d ≤ w500368 d r s l m κ ∧ ∀ j < d + 1, v387176 d s l m κ j ≤ w500368 d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < w355979 m * (l + s + 1) + w354531 d κ (d + 1) := by unfold w355979; positivity
  have h2 : 100 * d * r ^ 4 ≤ w500368 d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : w355979 m * (l + s + 1) + w354531 d κ (d + 1) ≤ w500368 d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (w131521 hd κ hj.le)

theorem w910499 (d r s l m κ : ℕ) (ω : v574918 r → ℝ) {J : ℝ} (w513829 : 0 < J) (j : ℕ) :
    w868153 d r s l m κ (fun x => ω x / J) j = w868153 d r s l m κ ω j / J := by
  cases j with
  | zero => simp only [w868153]; ring
  | succ j => simp only [w868153, max_div_div_right w513829.le]; ring

theorem w729463 {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {ω : v574918 r → ℝ} (h : ∀ x, 0 ≤ ω x) (j : ℕ) :
    0 ≤ w868153 d r s l m κ ω j := by
  have h1 := h v574918.v604374
  have h2 := h v574918.w277002
  have h3 := h v574918.v599770
  have h4 := h v574918.v641011
  have h5 := h v574918.c
  have w911673 := h v574918.m
  have h7 : 0 ≤ max (ω v574918.a) (max (ω v574918.b) (ω v574918.c)) := (h v574918.a).trans (le_max_left _ _)
  have w376869 : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j with
  | zero => simp only [w868153]; positivity
  | succ j => simp only [w868153]; positivity

theorem w458562 (d t : ℕ) : 8 * d ≤ w807948 d t := by
  have h : d < 2 ^ d := Nat.lt_two_pow_self
  have e : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
  unfold w807948
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem w735042 (s d t : ℕ) : 2 * s + 1 ≤ w900349 s d t := by
  have h : 0 < (t + 2) * 2 ^ (d + 2) := by positivity
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) h
  unfold w900349
  rw [mul_assoc]
  omega

end w439130.v896959
