module

public import P.M16091
import P.M13521
import P.M21759
import P.M73642
import P.M10499
import P.M30703
import P.M89178
import P.M70864
import P.M89966

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w182518

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem w336888 {f g Θ : w.A.M.F} (h : w530770 f (g ⊞₂ Θ) ≤ w530770 f g + w530770 f Θ) :
    (f ⊞₂ g) ⊞₂ Θ = f ⊞₂ (g ⊞₂ Θ) := by
  have h1 := w678941.w592807 f g Θ
  have h2 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 0 := by linarith
  have h3 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) = 0 := by
    nlinarith [dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ))]
  exact dist_eq_zero.1 h3

theorem w013742 {X : Type} [MetricSpace X] [v767560 X] (a b : X) :
    dist (v767560.mid a b) a ≤ dist a b / 2 ∧ dist (v767560.mid a b) b ≤ dist a b / 2 := by
  have h1 := v767560.w283495 a b a
  have h2 := v767560.w283495 a b b
  rw [dist_self, dist_comm a (v767560.mid a b)] at h1
  rw [dist_self, dist_comm b (v767560.mid a b), dist_comm b a] at h2
  have d0 := dist_nonneg (x := a) (y := b)
  constructor
  · nlinarith [dist_nonneg (x := v767560.mid a b) (y := a)]
  · nlinarith [dist_nonneg (x := v767560.mid a b) (y := b)]

theorem w901988 {X : Type} [MetricSpace X] [v767560 X] {a b b' m w929335 : X} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (ha : dist m a ≤ dist (v767560.mid a b) a)
    (hb : dist m w929335 ≤ dist (v767560.mid a b) b) (w075897 : dist w929335 b' ≤ ε₁) (hd : dist a b ≤ dist a b' + ε₂) :
    dist m (v767560.mid a b') ^ 2 ≤ (ε₁ + ε₂) * (dist a b' + ε₁ + ε₂) := by
  obtain ⟨m1, w066881⟩ := w013742 a b
  have w960052 : dist m a ≤ dist a b / 2 := ha.trans m1
  have hmb : dist m b' ≤ dist a b / 2 + ε₁ := (dist_triangle m w929335 b').trans (by linarith [hb.trans w066881])
  have hc := v767560.w283495 a b' m
  have d0 := dist_nonneg (x := a) (y := b)
  have d1 := dist_nonneg (x := a) (y := b')
  have e0 := dist_nonneg (x := m) (y := a)
  have e1 := dist_nonneg (x := m) (y := b')
  have w537118 : dist m a ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have w582664 : dist m b' ^ 2 ≤ (dist a b / 2 + ε₁) ^ 2 := by nlinarith
  have sc : (dist a b / 2 + ε₁) ^ 2 ≤ (dist a b' / 2 + (ε₁ + ε₂)) ^ 2 := by nlinarith
  nlinarith

theorem w188019 (hT : w841544 sc) {s d : ℝ} (hs0 : 0 ≤ s)
    (hd : d ≤ 2 * √(6 * s * (sc.T ^ (1 / 1000 : ℝ) + 1))) (w579870 : 0 ≤ d) :
    √((2 * (√s * v670591 sc 2) + 2 * √(6 * s / sc.T)) * (d + 2 * (√s * v670591 sc 2) + 2 * √(6 * s / sc.T))) ≤
      v670591 sc 3 * √s := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w648977 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  set T := sc.T with w954161
  have e2 : v670591 sc 2 = T ^ (-((1 / 3 : ℝ) ^ 2)) := rfl
  have w694113 : v670591 sc 3 = T ^ (-((1 / 3 : ℝ) ^ 3)) := rfl
  rw [e2, w694113]
  set E2 := T ^ (-((1 / 3 : ℝ) ^ 2)) with w238992
  set w209888 := T ^ (-((1 / 3 : ℝ) ^ 3)) with w303042
  set t := T ^ (1 / 1000 : ℝ) with ht
  have w036361 : 0 < E2 := Real.rpow_pos_of_pos w404670 _
  have w834648 : 0 < w209888 := Real.rpow_pos_of_pos w404670 _
  have w159951 : E2 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have w038255 : 1 ≤ t := Real.one_le_rpow w857782 (by norm_num)
  have w707094 : √T * √T = T := Real.mul_self_sqrt w404670.le
  have w234203 : 0 < √T := Real.sqrt_pos.2 w404670
  have w859713 : (36 : ℝ) ≤ T :=
    calc (36 : ℝ) ≤ 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ ≤ T := w648977
  have w347834 : 6 ≤ √T := by
    rw [show (6 : ℝ) = √36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt w859713
  have w117673 : T ^ (-(1 / 2 : ℝ)) = 1 / √T := by
    rw [Real.rpow_neg w404670.le, Real.sqrt_eq_rpow]
    exact (one_div _).symm
  have w465448 : 6 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [w117673, div_le_div_iff₀ w404670 w234203]
    nlinarith
  have w254046 : E2 ^ 2 = T ^ (-(2 / 9 : ℝ)) := by
    rw [w238992, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w482033 : 6 / T ≤ E2 ^ 2 := by
    rw [w254046]
    exact w465448.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have w940935 : √(6 / T) ≤ E2 := by
    calc √(6 / T) ≤ √(E2 ^ 2) := Real.sqrt_le_sqrt w482033
      _ = E2 := Real.sqrt_sq w036361.le
  have w055818 : 0 ≤ √t := Real.sqrt_nonneg t
  have w508644 : 1 ≤ √t := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt w038255
  have w306891 : √(6 * (t + 1)) ≤ 4 * √t := by
    have : √(16 * t) = 4 * √t := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt (by linarith)
  have w916729 : √t = T ^ (1 / 2000 : ℝ) := by
    rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_mul w404670.le]
    norm_num
  have w081889 : w209888 ^ 2 = T ^ (-(2 / 27 : ℝ)) := by
    rw [w303042, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w310665 : (48 : ℝ) ≤ T ^ ((30 : ℕ) : ℝ)⁻¹ := by
    have h1 : ((48 : ℝ) ^ 30) ^ ((30 : ℕ) : ℝ)⁻¹ = 48 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : (48 : ℝ) ^ 30 ≤ T :=
      calc (48 : ℝ) ^ 30 ≤ 10 ^ 51 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := w648977
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have w036682 : 48 * (E2 * √t) ≤ w209888 ^ 2 := by
    have hc : T ^ ((30 : ℕ) : ℝ)⁻¹ ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have w728137 : E2 * √t * T ^ (1 / 27 - 1 / 2000 : ℝ) = w209888 ^ 2 := by
      rw [w916729, w081889, w238992, ← Real.rpow_add w404670, ← Real.rpow_add w404670]
      norm_num
    have hpos : 0 ≤ E2 * √t := by positivity
    calc 48 * (E2 * √t) ≤ T ^ (1 / 27 - 1 / 2000 : ℝ) * (E2 * √t) :=
          mul_le_mul_of_nonneg_right (w310665.trans hc) hpos
      _ = w209888 ^ 2 := by rw [mul_comm]; exact w728137
  set r := √s with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg s
  have w227885 : r ^ 2 = s := Real.sq_sqrt hs0
  have w453431 : √(6 * s / T) = r * √(6 / T) := by
    rw [show 6 * s / T = s * (6 / T) by ring, Real.sqrt_mul hs0]
  have w060296 : √(6 * s * (t + 1)) = r * √(6 * (t + 1)) := by
    rw [show 6 * s * (t + 1) = s * (6 * (t + 1)) by ring, Real.sqrt_mul hs0]
  rw [w453431]
  rw [w060296] at hd
  have w410382 : 0 ≤ √(6 / T) := Real.sqrt_nonneg _
  have hA : 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 4 * r * E2 := by nlinarith
  have w671926 : 0 ≤ 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have hB : d + 2 * (r * E2) + 2 * (r * √(6 / T)) ≤ 12 * r * √t := by
    have w376869 : d ≤ 8 * r * √t :=
      calc d ≤ 2 * (r * √(6 * (t + 1))) := hd
        _ ≤ 2 * (r * (4 * √t)) := by gcongr
        _ = 8 * r * √t := by ring
    have w139988 : r * E2 ≤ r * √t := mul_le_mul_of_nonneg_left (w159951.trans w508644) hr0
    linarith
  have hB0 : 0 ≤ d + 2 * (r * E2) + 2 * (r * √(6 / T)) := by positivity
  have w728137 : (2 * (r * E2) + 2 * (r * √(6 / T))) * (d + 2 * (r * E2) + 2 * (r * √(6 / T))) ≤ (w209888 * r) ^ 2 := by
    calc _ ≤ (4 * r * E2) * (12 * r * √t) := mul_le_mul hA hB hB0 (by positivity)
      _ = r ^ 2 * (48 * (E2 * √t)) := by ring
      _ ≤ r ^ 2 * w209888 ^ 2 := mul_le_mul_of_nonneg_left w036682 (by positivity)
      _ = (w209888 * r) ^ 2 := by ring
  calc _ ≤ √((w209888 * r) ^ 2) := Real.sqrt_le_sqrt w728137
    _ = w209888 * r := Real.sqrt_sq (by positivity)

end w920300.w182518
