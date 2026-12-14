module

public import P.M08252
public import P.M27586

@[expose] public section

open Filter Topology Set
namespace w357961.v767560.w372068
variable {X : Type*} [MetricSpace X] [v767560 X]

theorem w558385 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : w037192 x y t (w281695 x y t) := fun z => w773463 x y z ht

theorem w325004 : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem w525881 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist x (w281695 x y t) = t * dist x y :=
  (w558385 x y ht).left ht

theorem w038080 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : dist (w281695 x y t) y = (1 - t) * dist x y :=
  (w558385 x y ht).right ht

theorem w108909 (x y : X) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (w281695 x y s) (w281695 x y t) = |s - t| * dist x y := (w558385 x y hs).v930172 (w558385 x y ht) hs ht

theorem w626702 {x y p : X} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = w281695 x y t := by
  have e₁ : dist p x = t * dist x y := by linarith [dist_triangle x p y, dist_comm p x]
  have e₂ : dist p y = (1 - t) * dist x y := by linarith [dist_triangle x p y]
  have h := w773463 x y p ht
  rw [e₁, e₂] at h
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem w643257 (x y : X) : w281695 x y 0 = x := (w626702 (by simp) (by simp) (by simp)).symm

theorem w286529 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : w281695 x y t = w281695 y x (1 - t) := by
  refine w626702 ⟨by linarith [ht.2], by linarith [ht.1]⟩ ?_ ?_
  · rw [dist_comm, w038080 x y ht, dist_comm]
  · rw [dist_comm, w525881 x y ht, dist_comm, sub_sub_cancel]

theorem w039291 (x y : X) : mid x y = mid y x := by
  rw [mid, w286529 x y w325004, mid]
  norm_num

theorem w283495 (x y z : X) : dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  linarith [show dist z (mid x y) ^ 2 ≤ _ from w773463 x y z w325004]

theorem w005155 {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    (1 - t) * r + t * s ∈ Icc (0:ℝ) 1 :=
  convex_Icc (0:ℝ) 1 hr hs (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

theorem w832102 (x y : X) {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : w281695 (w281695 x y r) (w281695 x y s) t = w281695 x y ((1 - t) * r + t * s) := by
  have hu := w005155 hr hs ht
  refine (w626702 ht (le_of_eq ?_) (le_of_eq ?_)).symm
  · rw [w108909 x y hr hu, w108909 x y hr hs, show r - ((1 - t) * r + t * s) = t * (r - s) by ring,
      abs_mul, abs_of_nonneg ht.1, mul_assoc]
  · rw [w108909 x y hu hs, w108909 x y hr hs,
      show (1 - t) * r + t * s - s = (1 - t) * (r - s) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2),
      mul_assoc]

theorem w649846 {Y : Type*} [MetricSpace Y] [v767560 Y] {f : X → Y} (hf : LipschitzWith 1 f) {x y : X}
    (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f (w281695 x y t) = w281695 (f x) (f y) t := by
  refine w626702 ht ?_ ?_
  · simpa [h, w525881 x y ht] using hf.dist_le_mul x (w281695 x y t)
  · simpa [h, w038080 x y ht] using hf.dist_le_mul (w281695 x y t) y

theorem w295421 (x y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (w281695 x y t) (w281695 x y' t) ≤ t * dist y y' := by
  refine le_of_sq_le_sq ?_ (mul_nonneg ht.1 dist_nonneg)
  have h₁ := w773463 x y' (w281695 x y t) ht
  have h₂ := mul_le_mul_of_nonneg_left (w773463 x y y' ht) ht.1
  rw [dist_comm _ x, w525881 x y ht, dist_comm _ y'] at h₁
  rw [dist_comm y' x, dist_comm y' y] at h₂
  linarith

theorem w232291 (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (w281695 x y t) (w281695 x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h₁ := w295421 x y y' ht
  have h₂ := w295421 y' x x' (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [← w286529 x y' ht, ← w286529 x' y' ht] at h₂
  linarith [dist_triangle (w281695 x y t) (w281695 x y' t) (w281695 x' y' t)]

theorem w056797 {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) : Tendsto (fun i => w281695 (x i) (y i) (t i)) l (𝓝 (w281695 a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ⊢
  have hlim := (((ht.const_sub 1).mul hx).add (ht.mul hy)).add ((ht.sub_const τ).abs.mul_const (dist a b))
  simp only [mul_zero, sub_self, abs_zero, zero_mul, add_zero] at hlim
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hlim
  rw [← w108909 a b (h i) hτ]
  linarith [w232291 (x i) (y i) a b (h i), dist_triangle (w281695 (x i) (y i) (t i)) (w281695 a b (t i)) (w281695 a b τ)]

theorem w124297 (x x' y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have ht' := sub_nonneg.2 ht.2
  have h₁ := mul_le_mul_of_nonneg_left (w773463 x' y x ht) ht'
  have h₂ := mul_le_mul_of_nonneg_left (w773463 x' y y' ht) ht.1
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (w281695 x' y t)) 2)
    (mul_nonneg ht.1 ht')
  rw [dist_comm y' x', dist_comm y' y] at h₂
  linarith [sq_nonneg ((1 - t) * dist x (w281695 x' y t) - t * dist y' (w281695 x' y t))]

theorem w282220 (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := w124297 a b d c w325004
  rw [dist_comm a d, dist_comm d c] at h
  linarith

theorem w098123 (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hx
  · simp
  rcases eq_or_ne y y' with rfl | hy
  · simp
  have ha := dist_pos.2 hx
  have hb := dist_pos.2 hy
  have hab := add_pos ha hb
  have h := w124297 x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hab).2 (by linarith)⟩
  rw [show 1 - dist x x' / (dist x x' + dist y y') = dist y y' / (dist x x' + dist y y') by field_simp; ring] at h
  refine le_of_mul_le_mul_left (h.trans_eq ?_) (mul_pos (div_pos ha hab) (div_pos hb hab))
  ring

end w357961.v767560.w372068
