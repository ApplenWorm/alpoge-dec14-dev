module

public import P.M70436
public import P.M29940
import P.M07101

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w903466
variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]
section Metric
omit [v767560 X]
theorem v039638 (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y :=
  w903466.w889043 a x y
@[simp] theorem v720974 (x : X) : (0 : ℝ≥0) • x = 0 := w903466.zero_smul' x
@[simp] theorem v171606 (a : ℝ≥0) : a • (0 : X) = 0 := w539883.v171606 a
theorem w603083 (x : X) : 0 ≤ w225675 x := w539883.w603083 x
@[simp] theorem w986523 : w225675 (0 : X) = 0 := w539883.w986523
theorem w196176 {x : X} : w225675 x = 0 ↔ x = 0 := dist_eq_zero
theorem w889675 (a : ℝ≥0) (x : X) : w225675 (a • x) = a * w225675 x := w539883.w889675 a x
theorem w044525 (x y : X) : w530770 x y = w530770 y x := w539883.w044525 x y
theorem w206583 (x : X) : w530770 x x = w225675 x ^ 2 := w539883.w206583 x
@[simp] theorem w087532 (x : X) : w530770 x 0 = 0 := w539883.w087532 x
@[simp] theorem w468558 (x : X) : w530770 0 x = 0 := w539883.w468558 x
theorem v758105 (x y : X) : dist x y ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 - 2 * w530770 x y :=
  w539883.v758105 x y
theorem w248048 (x y : X) : |w530770 x y| ≤ w225675 x * w225675 y := by
  have h1 := abs_le.mp (abs_dist_sub_le x y 0)
  unfold w530770 w225675
  rw [abs_le]
  constructor <;> nlinarith [dist_nonneg (x := x) (y := y), dist_triangle_right x y 0]
theorem w491093 : Continuous fun p : X × X => w530770 p.1 p.2 := by
  unfold w530770 w225675
  fun_prop
theorem v984805 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := w539883.v984805
theorem w723331 {Y : Type*} [MetricSpace Y] [w903466 Y] {f : X → Y} (hf : Isometry f) (h0 : f 0 = 0)
    (x y : X) : w530770 (f x) (f y) = w530770 x y := by
  unfold w530770 w225675
  rw [← h0, hf.dist_eq, hf.dist_eq, hf.dist_eq]
end Metric
theorem w335579 (a b : ℝ≥0) (x y : X) : w530770 (a • x) (b • y) = a * b * w530770 x y :=
  w539883.w335579 a b x y
theorem w828581 (z x y : X) : w530770 z x + w530770 z y ≤ w530770 z (x ⊞₂ y) := w539883.w828581 z x y
theorem w909958 (x y : X) : w225675 (x ⊞₂ y) ^ 2 = w225675 x ^ 2 + w225675 y ^ 2 + 2 * w530770 x y :=
  w539883.w909958 x y
theorem w933315 (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' :=
  w539883.w933315 x y x' y'
theorem w809199 (x y : X) : dist x (x ⊞₂ y) = w225675 y := w539883.w809199 x y
theorem w097848 (x x' y y' : X) : w530770 x y - w530770 x' y - w530770 x y' + w530770 x' y' ≤ dist x x' * dist y y' :=
  w539883.w097848 x x' y y'
theorem w062227.v084743 {K : Set X} (h : w062227 K) {x y z : X} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) : x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := w539883.w832142 h hx hy hz
theorem w661912 (x y : X) : x ⊞₂ y = y ⊞₂ x := w539883.w661912 x y
@[simp] theorem w360789 (x : X) : x ⊞₂ 0 = x := w539883.w360789 x
@[simp] theorem w305512 (x : X) : 0 ⊞₂ x = x := by rw [w661912, w360789]
theorem w658576 (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := w539883.w658576 a x y
theorem w224828 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x :=
  w539883.w224828 a b x
theorem w773943 (a : ℝ≥0) (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    a • v767560.w281695 x y t = v767560.w281695 (a • x) (a • y) t := w539883.w773943 a x y ht
theorem w918220 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    v767560.w281695 x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := w539883.w918220 x y ht
theorem w275544 (x y : X) : v767560.mid x y = (1 / 2 : ℝ≥0) • (x ⊞₂ y) := by
  show _ = (1 / 2 : ℝ≥0) • ((2 : ℝ≥0) • _)
  norm_num [smul_smul]
theorem w000746 (x y y' : X) : w530770 x y - w530770 x y' ≤ w225675 x * dist y y' := by
  simpa [w225675] using w097848 x 0 y y'
theorem w366186 (x y y' : X) : |w530770 x y - w530770 x y'| ≤ w225675 x * dist y y' :=
  abs_sub_le_iff.mpr ⟨w000746 x y y', dist_comm y y' ▸ w000746 x y' y⟩
theorem w126598 (a : ℝ≥0) (x y : X) : w530770 (a • x) y = a * w530770 x y :=
  w539883.w126598 a x y
theorem w659468 (a : ℝ≥0) (x y : X) : w530770 x (a • y) = a * w530770 x y :=
  w539883.w659468 a x y
theorem w135531 (z : X) : v767560.w496661 (w530770 z) := w539883.w135531 z
theorem w327532 : Continuous fun p : X × X => p.1 ⊞₂ p.2 := w539883.w327532
theorem w966426 {w x y : X} (h : w225675 w ≤ w225675 (x ⊞₂ y)) (h' : w225675 (x ⊞₂ y) ^ 2 ≤ w530770 w x + w530770 w y) :
    w = x ⊞₂ y := w539883.w966426 h h'

theorem w191633 {Y : Type*} [MetricSpace Y] [w903466 Y] [v767560 Y] {f : X → Y}
    (hf : LipschitzWith 1 f)
    (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x) {x y : X} (h : dist (f x) (f y) = dist x y) :
    f (x ⊞₂ y) = f x ⊞₂ f y := by
  have hx := v767560.w283495 x y x
  have hy := v767560.w283495 x y y
  have hp := v767560.w283495 (f x) (f y) (f (v767560.mid x y))
  have l1 := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (v767560.mid x y) x) 2
  have w079641 := pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul (v767560.mid x y) y) 2
  simp [h, dist_comm (v767560.mid x y), dist_comm y x] at l1 w079641 hx hy hp
  have hm : f (v767560.mid x y) = v767560.mid (f x) (f y) := dist_le_zero.mp (by nlinarith)
  show f ((2 : ℝ≥0) • _) = (2 : ℝ≥0) • _
  rw [hs, hm]
theorem w051577 {K : Set X} (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) : v767560.w258758 K := fun x hx y hy t ht => by
  rw [w918220 x y ht]
  exact hb _ (hs _ _ hx) _ (hs _ _ hy)
theorem w701848 {K : Set X} (h : v767560.w258758 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) : x ⊞₂ y ∈ K :=
  hs 2 _ (h x hx y hy _ w539883.w325004)
theorem w303733 {K : Set X} (h : v767560.w248633 K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    w530770 z (v767560.proj K z) = w225675 (v767560.proj K z) ^ 2 ∧
      ∀ u ∈ K, w530770 z u ≤ w530770 (v767560.proj K z) u :=
  w539883.w303733 h hs z
theorem w142297 [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) :
    (∀ u, ∑ i ∈ s, w i * w530770 (x i) u ≤ w530770 (v767560.w831868 s w x) u) ∧
      ∑ i ∈ s, w i * w530770 (x i) (v767560.w831868 s w x) = w225675 (v767560.w831868 s w x) ^ 2 :=
  w539883.w142297 s w x h0 h1
theorem w629692 (x : ℕ → X) (n : ℕ) :
    v767560.w901257 x n = ((n : ℝ≥0) + 1)⁻¹ • w502595 x (n + 1) :=
  w539883.w629692 x n
theorem w172238 (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, w530770 z (x i) ≤ w530770 z (w502595 x n) :=
  w539883.w172238 z x n
theorem w627611 (V x y : X) : Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  w539883.w627611 V x y
theorem w520121 (x : X) : v767560.w375085 (fun t : ℝ≥0 => t • x) (w225675 x) := fun s t =>
  (w903466.w373261 s t x).trans (mul_comm _ _)
theorem w853980 (x n : X) : v767560.w427330 (fun t : ℝ≥0 => t • x) n = w530770 x n :=
  w539883.w853980 x n
end w903466

end w357961
