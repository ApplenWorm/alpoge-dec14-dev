module
public import P.M10674

@[expose] public section

open scoped NNReal
namespace w883580
open w357961 w357961.w903466

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

theorem w380337 (x y z : X) :
    dist z (v767560.mid x y) ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4 := by
  have h := v767560.w773463 x y z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e : v767560.mid x y = v767560.w281695 x y (1 / 2) := rfl
  rw [e]
  linarith

theorem w665825 (x y : X) : dist x (v767560.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := w380337 x y x
  rw [dist_self] at h
  linarith

theorem w511380 (x y : X) : dist y (v767560.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := w380337 x y y
  rw [dist_self, dist_comm y x] at h
  linarith

theorem w756803 (x y a b : X) :
    dist x b ^ 2 + dist y a ^ 2 ≤ dist x a ^ 2 + dist y b ^ 2 + 2 * dist x y * dist a b := by
  have h := w097848 x y a b
  have e1 := v758105 x a
  have e2 := v758105 y a
  have w694113 := v758105 x b
  have w033666 := v758105 y b
  linarith

theorem w440404 (x y : X) : x ⊞₂ y = v767560.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) := by
  rw [w275544, ← w658576, smul_smul]
  norm_num

theorem w154296 {A B F x y S : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F)
    (hS : S = A ⊞₂ B) : dist (x ⊞₂ y) (S ⊞₂ (2 * r) • F) ^ 2 ≤ dist A B ^ 2 - dist x y ^ 2 := by
  have w733626 : w225675 x ^ 2 = w225675 A ^ 2 + r ^ 2 * w225675 F ^ 2 + 2 * r * w530770 A F := by
    rw [hx, w909958, w889675, w659468]; ring
  have ny : w225675 y ^ 2 = w225675 B ^ 2 + r ^ 2 * w225675 F ^ 2 + 2 * r * w530770 B F := by
    rw [hy, w909958, w889675, w659468]; ring
  have w253057 : w225675 S ^ 2 = w225675 A ^ 2 + w225675 B ^ 2 + 2 * w530770 A B := by rw [hS, w909958]
  have nu := w909958 x y
  have w733006 : w225675 (S ⊞₂ (2 * r) • F) ^ 2 = w225675 S ^ 2 + 4 * r ^ 2 * w225675 F ^ 2 + 4 * r * w530770 S F := by
    rw [w909958, w889675, w659468]; push_cast; ring
  have duv := v758105 (x ⊞₂ y) (S ⊞₂ (2 * r) • F)
  have w734848 := v758105 x y
  have w363657 := v758105 A B
  have p1 := w828581 (x ⊞₂ y) S ((2 * r) • F)
  rw [w659468] at p1
  push_cast at p1
  have p2 := w828581 S x y
  have w042049 := w828581 S A (r • F)
  rw [w659468, ← hx] at w042049
  have w182631 := w828581 S B (r • F)
  rw [w659468, ← hy] at w182631
  have w682313 := w828581 A A B
  rw [← hS, w206583] at w682313
  have w734003 := w828581 B A B
  rw [← hS, w206583] at w734003
  have w868376 := w828581 F x y
  rw [w044525 F (x ⊞₂ y)] at w868376
  have w849435 := w828581 F A (r • F)
  rw [w659468, w206583, ← hx, w044525 F A] at w849435
  have w268965 := w828581 F B (r • F)
  rw [w659468, w206583, ← hy, w044525 F B] at w268965
  have hr : (0 : ℝ) ≤ r := r.2
  have w622047 := mul_le_mul_of_nonneg_left (le_trans (add_le_add w849435 w268965) w868376) (by positivity : (0 : ℝ) ≤ 2 * r)
  have c1 := w044525 (x ⊞₂ y) S
  have w915672 := w044525 A S
  have w905775 := w044525 B S
  have w383179 := w044525 B A
  linarith

theorem w366287 (A B F : X) (r : ℝ≥0) :
    dist ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) ^ 2 =
      (dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) ^ 2 + dist ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) ^ 2) / 2 -
        dist A B ^ 2 - 4 * r * (w530770 (A ⊞₂ B) F - w530770 A F - w530770 B F) := by
  have d1 := v758105 ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B)
  have d2 := v758105 ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F))
  have d3 := v758105 ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F))
  have w485701 := v758105 A B
  have n1 : w225675 ((2 : ℝ≥0) • (r • F)) = 2 * r * w225675 F := by rw [w889675, w889675]; push_cast; ring
  have w570428 : w225675 ((2 : ℝ≥0) • A) = 2 * w225675 A := by rw [w889675]; push_cast; ring
  have w074350 : w225675 ((2 : ℝ≥0) • B) = 2 * w225675 B := by rw [w889675]; push_cast; ring
  have w809400 := w909958 A B
  have w674330 : w530770 ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) = 2 * r * w530770 (A ⊞₂ B) F := by
    rw [w126598, w126598, w044525 F]; push_cast; ring
  have w399631 : w530770 ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) = 4 * r * w530770 A F := by
    rw [w335579, w659468]; push_cast; ring
  have w514551 : w530770 ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) = 4 * r * w530770 B F := by
    rw [w335579, w659468]; push_cast; ring
  rw [n1, w809400, w674330] at d1
  rw [w570428, n1, w399631] at d2
  rw [w074350, n1, w514551] at d3
  rw [d1, d2, d3]
  linarith

theorem w988105 {a b f x y S : X} (hx : x = v767560.mid a f) (hy : y = v767560.mid b f)
    (hS : S = v767560.mid a b) :
    dist f S ^ 2 ≤ (dist a f ^ 2 + dist b f ^ 2) / 2 + dist x y * dist a b - dist a b ^ 2 / 2 - dist x y ^ 2 := by
  have h1 := w380337 x y f
  have h2 := w511380 a f
  rw [← hx] at h2
  have h3 := w511380 b f
  rw [← hy] at h3
  have h4 := w380337 x y S
  rw [dist_comm S x, dist_comm S y] at h4
  have h5 := w380337 a b x
  rw [← hS] at h5
  have w911673 := w380337 a b y
  rw [← hS] at w911673
  have h7 := w665825 a f
  rw [← hx, dist_comm a x] at h7
  have w376869 := w665825 b f
  rw [← hy, dist_comm b y] at w376869
  have w004267 := w756803 x y a b
  have w754179 := dist_triangle f (v767560.mid x y) S
  rw [dist_comm (v767560.mid x y) S] at w754179
  have w206190 := pow_le_pow_left₀ dist_nonneg w754179 2
  have h12 := sq_nonneg (dist f (v767560.mid x y) - dist S (v767560.mid x y))
  nlinarith

theorem w039383 {A B F x y : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F) :
    (dist A B - dist x y) ^ 2 ≤ 4 * r * (w530770 (A ⊞₂ B) F - w530770 A F - w530770 B F) := by
  have key := w988105 (hx.trans (w440404 A (r • F))) (hy.trans (w440404 B (r • F)))
    (w440404 A B)
  have w555261 := w366287 A B F r
  have w583928 : dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • B) = 2 * dist A B := by rw [w903466.v039638]; push_cast; ring
  rw [w583928] at key
  nlinarith

theorem w302786 {c D t : ℝ} (hD0 : 0 ≤ D) (w058356 : D ≤ c) (h : (c - D) ^ 2 ≤ 4 * t) :
    c ^ 2 - D ^ 2 ≤ 4 * c * √t := by
  have ht : 0 ≤ t := by nlinarith [sq_nonneg (c - D)]
  have hs := Real.sq_sqrt ht
  have hs0 := Real.sqrt_nonneg t
  have h1 : c - D ≤ 2 * √t := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < c - D + 2 * √t)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c + D),
    mul_le_mul_of_nonneg_left (by linarith : c + D ≤ 2 * c) (by linarith : (0 : ℝ) ≤ 2 * √t)]

theorem w880118 (A B F : X) (r : ℝ≥0) :
    dist ((A ⊞₂ r • F) ⊞₂ (B ⊞₂ r • F)) ((A ⊞₂ B) ⊞₂ (2 * r) • F) ^ 2 ≤
      4 * dist A B * √(r * (w530770 (A ⊞₂ B) F - w530770 A F - w530770 B F)) := by
  have h1 := w154296 (A := A) (B := B) (F := F) (r := r) rfl rfl rfl
  have h2 := w039383 (A := A) (B := B) (F := F) (r := r) (x := A ⊞₂ r • F) (y := B ⊞₂ r • F) rfl rfl
  have hD : dist (A ⊞₂ r • F) (B ⊞₂ r • F) ≤ dist A B := by
    have h := w933315 A (r • F) B (r • F)
    rwa [dist_self, add_zero] at h
  refine h1.trans (w302786 dist_nonneg hD ?_)
  linarith

end w883580
