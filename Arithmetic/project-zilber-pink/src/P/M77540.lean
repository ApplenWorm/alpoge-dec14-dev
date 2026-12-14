module

public import P.M08252
public import P.M27586

@[expose] public section

open Filter Topology Set
namespace w357961.v767560.w372068
variable {X : Type*} [MetricSpace X] [v767560 X]

private theorem w081032 {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1 - t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩

theorem w558385 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : w037192 x y t (w281695 x y t) :=
  fun z => w773463 x y z ht

theorem w325004 : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem w525881 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist x (w281695 x y t) = t * dist x y := (w558385 x y ht).left ht

theorem w038080 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (w281695 x y t) y = (1 - t) * dist x y := (w558385 x y ht).right ht

theorem w108909 (x y : X) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (w281695 x y s) (w281695 x y t) = |s - t| * dist x y :=
  (w558385 x y hs).v930172 (w558385 x y ht) hs ht

theorem w626702 {x y p : X} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = w281695 x y t := by
  have h := w773463 x y p ht
  rw [dist_comm p x] at h
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₁ 2) (sub_nonneg.2 ht.2)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₂ 2) ht.1
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := p) (y := w281695 x y t)])

theorem w643257 (x y : X) : w281695 x y 0 = x :=
  (w626702 ⟨le_rfl, zero_le_one⟩ (by simp) (by simp)).symm

theorem w286529 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : w281695 x y t = w281695 y x (1 - t) :=
  w626702 (w081032 ht)
    (le_of_eq (by rw [dist_comm y, w038080 x y ht, dist_comm y x]))
    (le_of_eq (by rw [dist_comm _ x, w525881 x y ht, sub_sub_cancel, dist_comm y x]))

theorem w039291 (x y : X) : mid x y = mid y x := by
  show w281695 x y (1 / 2) = w281695 y x (1 / 2)
  rw [w286529 x y w325004]; norm_num

theorem w283495 (x y z : X) :
    dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  (w773463 x y z w325004).trans_eq (by ring)

theorem w005155 {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : (1 - t) * r + t * s ∈ Icc (0:ℝ) 1 :=
  ⟨by nlinarith [hr.1, hs.1, ht.1, ht.2], by nlinarith [hr.2, hs.2, ht.1, ht.2]⟩

theorem w832102 (x y : X) {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : w281695 (w281695 x y r) (w281695 x y s) t = w281695 x y ((1 - t) * r + t * s) := by
  have h1 := w773463 (w281695 x y r) (w281695 x y s) x ht
  have h2 := w773463 (w281695 x y r) (w281695 x y s) y ht
  simp only [w108909 x y hr hs, mul_pow, sq_abs, w525881 x y hr,
    w525881 x y hs, dist_comm y, w038080 x y hr, w038080 x y hs] at h1 h2
  have hu := w005155 hr hs ht
  refine w626702 hu (by nlinarith [mul_nonneg hu.1 (dist_nonneg (x := x) (y := y))]) ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (dist_nonneg (x := x) (y := y))]

theorem w649846 {Y : Type*} [MetricSpace Y] [v767560 Y] {f : X → Y} (hf : LipschitzWith 1 f)
    {x y : X} (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    f (w281695 x y t) = w281695 (f x) (f y) t :=
  w626702 ht ((hf.dist_le_mul _ _).trans (by simp [w525881 x y ht, h]))
    ((hf.dist_le_mul _ _).trans (by simp [w038080 x y ht, h]))

theorem w295421 (x y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (w281695 x y t) (w281695 x y' t) ≤ t * dist y y' := by
  have h1 := w773463 x y (w281695 x y' t) ht
  have h2 := w773463 x y' y ht
  rw [dist_comm (w281695 x y' t) x, w525881 x y' ht, dist_comm (w281695 x y' t) y] at h1
  rw [dist_comm y x] at h2
  rw [dist_comm]
  nlinarith [mul_le_mul_of_nonneg_left h2 ht.1, mul_nonneg ht.1 (dist_nonneg (x := y) (y := y')),
    dist_nonneg (x := w281695 x y' t) (y := w281695 x y t)]

theorem w232291 (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (w281695 x y t) (w281695 x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h := w295421 y' x x' (w081032 ht)
  rw [← w286529 x y' ht, ← w286529 x' y' ht] at h
  linarith [dist_triangle (w281695 x y t) (w281695 x y' t) (w281695 x' y' t), w295421 x y y' ht]

theorem w056797 {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ))
    (h : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) : Tendsto (fun i => w281695 (x i) (y i) (t i)) l (𝓝 (w281695 a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ht ⊢
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_)
    (g := fun i => dist (x i) a + dist (y i) b + |t i - τ| * dist a b) ?_
  · nlinarith [dist_triangle (w281695 (x i) (y i) (t i)) (w281695 a b (t i)) (w281695 a b τ), (h i).1,
      (h i).2, w232291 (x i) (y i) a b (h i), w108909 a b (h i) hτ,
      dist_nonneg (x := x i) (y := a), dist_nonneg (x := y i) (y := b)]
  · simpa [Real.dist_eq] using (hx.add hy).add (ht.mul_const (dist a b))

theorem w124297 (x x' y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have hm1 := w773463 x' y x ht
  have w304552 := w773463 x' y y' ht
  rw [dist_comm y' x', dist_comm y' y] at w304552
  have hsq := pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (w281695 x' y t)) 2
  have w846707 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  nlinarith [mul_le_mul_of_nonneg_left hsq w846707, mul_le_mul_of_nonneg_left hm1 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left w304552 ht.1,
    sq_nonneg ((1 - t) * dist x (w281695 x' y t) - t * dist y' (w281695 x' y t))]

theorem w282220 (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := w124297 a b d c w325004
  rw [dist_comm a d, dist_comm d c] at h
  linarith

theorem w098123 (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hA
  · simp
  rcases eq_or_ne y y' with rfl | hB
  · simp
  have hA := dist_pos.2 hA
  have hB := dist_pos.2 hB
  have hs : 0 < dist x x' + dist y y' := by positivity
  have h := w124297 x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hs).2 (by linarith)⟩
  rw [one_sub_div hs.ne', add_sub_cancel_left] at h
  field_simp at h
  nlinarith [mul_pos (mul_pos hA hB) (pow_pos hs 2)]

end w357961.v767560.w372068
