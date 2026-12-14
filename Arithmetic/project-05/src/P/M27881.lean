module

public import P.M84332

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

class w593988 (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  w530770 : X → X → ℝ
  w044525 : ∀ x y, w530770 x y = w530770 y x
  w375710 : ∀ x y, dist x y ^ 2 = w530770 x x + w530770 y y - 2 * w530770 x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  w335579 : ∀ (t : ℝ≥0) x y, w530770 (t • x) y = t * w530770 x y
  w445646 : ∀ z x y, w530770 z x + w530770 z y ≤ w530770 z (box x y)
  w661912 : ∀ x y, box x y = box y x
  w360789 : ∀ x, box x 0 = x
  w658576 : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  w293002 : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  w666272 : ∀ x y, w530770 (box x y) (box x y) = w530770 x x + w530770 y y + 2 * w530770 x y
  w353840 : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export w593988 (w530770)
infixl:65 " ⊞ " => w593988.box

noncomputable abbrev w225675 {X : Type*} [w593988 X] (x : X) : ℝ := dist x 0

section w725101
variable {Y : Type*} [MetricSpace Y] [w903466 Y] [v767560 Y]
theorem w757738 (x y : Y) : w903466.w530770 x y = w903466.w530770 y x := w903466.w044525 x y
theorem w222326 (x y : Y) : dist x y ^ 2 = w903466.w530770 x x + w903466.w530770 y y - 2 * w903466.w530770 x y := by
  rw [w903466.w206583, w903466.w206583, w903466.v758105]
theorem w090086 (t : ℝ≥0) (x y : Y) : w903466.w530770 (t • x) y = t * w903466.w530770 x y := w903466.w126598 t x y
theorem w675547 (x y : Y) : w903466.box x y = w903466.box y x := w903466.w661912 x y
theorem w145691 (x : Y) : w903466.box x 0 = x := w903466.w360789 x
theorem w390349 (t : ℝ≥0) (x y : Y) : t • w903466.box x y = w903466.box (t • x) (t • y) :=
  w903466.w658576 t x y
theorem w949865 (s t : ℝ≥0) (x : Y) : w903466.box (s • x) (t • x) = (s + t) • x :=
  w903466.w224828 s t x
theorem w739568 (x y : Y) : w903466.w530770 (w903466.box x y) (w903466.box x y) =
    w903466.w530770 x x + w903466.w530770 y y + 2 * w903466.w530770 x y := by
  rw [w903466.w206583, w903466.w206583, w903466.w206583, w903466.w909958]
theorem w966168 (x y y' : Y) : dist (w903466.box x y) (w903466.box x y') ≤ dist y y' := by
  simpa only [dist_self, zero_add] using w903466.w933315 x y x y'
end w725101

@[reducible] noncomputable def w593988.v052705 {Y : Type*} [MetricSpace Y] [w903466 Y] [v767560 Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, w903466.box x y ∈ S) :
    w593988 S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨w903466.box x.1 y.1, hb _ x.2 _ y.2⟩
  w530770 x y := w903466.w530770 x.1 y.1
  w044525 x y := w757738 x.1 y.1
  w375710 x y := w222326 x.1 y.1
  zero_smul' x := Subtype.ext (w903466.zero_smul' x.1)
  w335579 t x y := w090086 t x.1 y.1
  w445646 z x y := w903466.w828581 z.1 x.1 y.1
  w661912 x y := Subtype.ext (w675547 x.1 y.1)
  w360789 x := Subtype.ext (w145691 x.1)
  w658576 t x y := Subtype.ext (w390349 t x.1 y.1)
  w293002 s t x := Subtype.ext (w949865 s t x.1)
  w666272 x y := w739568 x.1 y.1
  w353840 x y y' := w966168 x.1 y.1 y'.1

namespace w593988
variable {X : Type*} [w593988 X]
@[simp] theorem w386092 (x : X) : w530770 0 x = 0 := by
  rw [← zero_smul' x, w335579, NNReal.coe_zero, zero_mul]
@[simp] theorem w935995 (x : X) : w530770 x 0 = 0 := by rw [w044525, w386092]
theorem w803044 (x : X) : w225675 x ^ 2 = w530770 x x := by
  rw [w375710, w935995, w935995, mul_zero, add_zero, sub_zero]
@[simp] theorem w575622 (t : ℝ≥0) : t • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]
theorem w760490 (t : ℝ≥0) (x y : X) : w530770 x (t • y) = t * w530770 x y := by rw [w044525, w335579, w044525]
theorem w360990 (x y : X) : w530770 x y = (w225675 x ^ 2 + w225675 y ^ 2 - dist x y ^ 2) / 2 := by
  rw [w803044, w803044, w375710]
  ring
theorem w248048 (x y : X) : |w530770 x y| ≤ w225675 x * w225675 y := by
  have h₁ : dist x y ≤ w225675 x + w225675 y := dist_triangle_right x y 0
  have h₂ : |w225675 x - w225675 y| ≤ dist x y := abs_dist_sub_le x y 0
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₄
  rw [w360990, abs_le]
  constructor <;> linarith
theorem v039638 (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, w375710, w375710]
  simp only [w335579, w760490]
  ring
theorem w889675 (t : ℝ≥0) (x : X) : w225675 (t • x) = t * w225675 x := by
  rw [w225675, w225675, ← v039638, w575622]
theorem w800711 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * w225675 x := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, sq_abs, w375710, w803044]
  simp only [w335579, w760490]
  ring
theorem w735373 (x y y' : X) : w530770 x y - w530770 x y' ≤ w225675 x * dist y y' := by
  have w278090 : ∀ t : ℝ≥0, t * (2 * (w530770 x y - w530770 x y' - w225675 x * dist y y')) ≤
      w530770 y y + 2 * w225675 y * dist y y' + dist y y' ^ 2 := fun t => by
    have h₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle (t • x) y y') 2
    have h₂ : dist (t • x) y ≤ t * w225675 x + w225675 y := w889675 t x ▸ dist_triangle_right (t • x) y 0
    have h₃ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := y) (y := y'))
    have h₄ : 0 ≤ w530770 y' y' := w803044 y' ▸ sq_nonneg _
    rw [add_sq, w375710 (t • x) y, w375710 (t • x) y', w335579 t x y, w335579 t x y'] at h₁
    linarith
  by_contra h
  have hpos : 0 < 2 * (w530770 x y - w530770 x y' - w225675 x * dist y y') := by linarith
  obtain ⟨t, ht⟩ := exists_nat_gt
    ((w530770 y y + 2 * w225675 y * dist y y' + dist y y' ^ 2) / (2 * (w530770 x y - w530770 x y' - w225675 x * dist y y')))
  rw [div_lt_iff₀ hpos] at ht
  exact absurd (w278090 t) (not_le.2 ht)
theorem w266899 (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle _ (x' ⊞ y) _).trans (add_le_add ?_ (w353840 x' y y'))
  rw [w661912 x y, w661912 x' y]
  exact w353840 y x x'
theorem w919409 (x y : X) : dist x (x ⊞ y) ≤ w225675 y := by
  simpa only [w360789, dist_comm (0 : X) y] using w353840 x 0 y
theorem v990159 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have h := w445646 z x y
  simp only [w375710, w335579, w760490, w666272]
  push_cast
  linarith
theorem w491093 : Continuous fun p : X × X => w530770 p.1 p.2 := by
  simp only [w360990]
  fun_prop
theorem w327532 : Continuous fun p : X × X => p.1 ⊞ p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => w266899 q.1 p.1 q.2 p.2) ?_
  exact (by fun_prop : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2).tendsto' p 0 (by simp)
theorem w629375 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => dist_triangle _ (q.1 • p.2) _) ?_
  simp only [v039638, w800711]
  exact (by fun_prop : Continuous fun q : ℝ≥0 × X =>
    q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * w225675 p.2).tendsto' p 0 (by simp)
end w593988

structure w420173 (X : Type*) [w593988 X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  w952185 : ∀ a b, comb (a + b) = comb a ⊞ comb b
  w872667 : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  w538123 : ∀ a b, w530770 (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace w420173
variable {X : Type*} [w593988 X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : w420173 X ι Γ)
theorem w551830 : c.comb 0 = 0 := by
  rw [← w593988.zero_smul' (c.comb 0), ← c.w872667, smul_zero]
theorem w350101 (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  rw [w593988.w375710, two_mul]
  nth_rw 2 [w593988.w044525 (c.comb a) (c.comb b)]
  simp only [c.w538123, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem w395322 : Continuous c.comb := by
  refine continuous_iff_continuousAt.2 fun b => tendsto_iff_dist_tendsto_zero.2 ?_
  have h : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.w350101, Real.sqrt_sq dist_nonneg]
  rw [h]
  exact (by fun_prop : Continuous fun a : ι → ℝ≥0 =>
    √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j))).tendsto' b 0 (by simp)
theorem w207127 {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    w530770 (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * w530770 (c.comb (e k)) (c.comb a) := by
  simp only [c.w538123, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem w079297 {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : w420173 X κ fun k l => w530770 (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k), fun a b => ?_, fun t a => ?_, fun a b => ?_⟩, fun _ => rfl, fun k => ?_⟩
  · simp only [← c.w952185, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [← c.w872667, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  · rw [c.w207127]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [w593988.w044525, c.w207127, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [w593988.w044525]
    ring
  · simp [Pi.single_apply]
end w420173

end w357961.w075803
