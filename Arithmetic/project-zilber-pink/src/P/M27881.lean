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
theorem w757738 (x y : Y) : w903466.w530770 x y = w903466.w530770 y x := by
  exact w903466.w044525 x y
theorem w222326 (x y : Y) : dist x y ^ 2 = w903466.w530770 x x + w903466.w530770 y y - 2 * w903466.w530770 x y := by
  rw [w903466.v758105, w903466.w206583, w903466.w206583]
theorem w090086 (t : ℝ≥0) (x y : Y) : w903466.w530770 (t • x) y = t * w903466.w530770 x y := by
  exact w903466.w126598 t x y
theorem w675547 (x y : Y) : w903466.box x y = w903466.box y x := by
  exact w903466.w661912 x y
theorem w145691 (x : Y) : w903466.box x 0 = x := by
  exact w903466.w360789 x
theorem w390349 (t : ℝ≥0) (x y : Y) : t • w903466.box x y = w903466.box (t • x) (t • y) := by
  exact w903466.w658576 t x y
theorem w949865 (s t : ℝ≥0) (x : Y) : w903466.box (s • x) (t • x) = (s + t) • x := by
  exact w903466.w224828 s t x
theorem w739568 (x y : Y) : w903466.w530770 (w903466.box x y) (w903466.box x y) =
    w903466.w530770 x x + w903466.w530770 y y + 2 * w903466.w530770 x y := by
  rw [w903466.w206583, w903466.w909958, w903466.w206583, w903466.w206583]
theorem w966168 (x y y' : Y) : dist (w903466.box x y) (w903466.box x y') ≤ dist y y' := by
  have h := w903466.w933315 x y x y'
  rwa [dist_self, zero_add] at h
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
  have h := w335579 (0 : ℝ≥0) x x
  rwa [zero_smul', NNReal.coe_zero, zero_mul] at h
@[simp] theorem w935995 (x : X) : w530770 x 0 = 0 := by
  rw [w044525]
  exact w386092 x
theorem w803044 (x : X) : w225675 x ^ 2 = w530770 x x := by
  have h := w375710 x 0
  simp only [w935995, mul_zero, add_zero, sub_zero] at h
  exact h
@[simp] theorem w575622 (t : ℝ≥0) : t • (0 : X) = 0 := by
  calc t • (0 : X) = t • ((0 : ℝ≥0) • (0 : X)) := by rw [zero_smul']
    _ = (t * 0) • (0 : X) := (mul_smul t 0 (0 : X)).symm
    _ = 0 := by rw [mul_zero, zero_smul']
theorem w760490 (t : ℝ≥0) (x y : X) : w530770 x (t • y) = t * w530770 x y := by
  rw [w044525 x (t • y), w335579, w044525 y x]
theorem w360990 (x y : X) : w530770 x y = (w225675 x ^ 2 + w225675 y ^ 2 - dist x y ^ 2) / 2 := by
  have h := w375710 x y
  rw [w803044, w803044]
  linarith
theorem w248048 (x y : X) : |w530770 x y| ≤ w225675 x * w225675 y := by
  have w974735 : dist x y ≤ w225675 x + w225675 y := dist_triangle_right x y 0
  have w127870 : |w225675 x - w225675 y| ≤ dist x y := abs_dist_sub_le x y 0
  have hd : 0 ≤ dist x y := dist_nonneg
  have hx : 0 ≤ w225675 x := dist_nonneg
  have hy : 0 ≤ w225675 y := dist_nonneg
  have w676034 : dist x y ^ 2 ≤ (w225675 x + w225675 y) ^ 2 := pow_le_pow_left₀ hd w974735 2
  have w039418 : (w225675 x - w225675 y) ^ 2 ≤ dist x y ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) w127870 2
  rw [w360990, abs_le]
  constructor <;> nlinarith
theorem v039638 (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  have ht : (0 : ℝ) ≤ t := t.2
  have hsq : dist (t • x) (t • y) ^ 2 = ((t : ℝ) * dist x y) ^ 2 := by
    rw [mul_pow, w375710, w375710, w335579, w335579, w760490, w760490, w335579, w760490]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).1 hsq
theorem w889675 (t : ℝ≥0) (x : X) : w225675 (t • x) = t * w225675 x := by
  unfold w225675
  conv_lhs => rw [← w575622 (X := X) t]
  exact v039638 t x 0
theorem w800711 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * w225675 x := by
  have hsq : dist (s • x) (t • x) ^ 2 = (|(s : ℝ) - t| * w225675 x) ^ 2 := by
    rw [mul_pow, sq_abs, w803044, w375710]
    simp only [w335579, w760490]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).1 hsq
theorem w735373 (x y y' : X) : w530770 x y - w530770 x y' ≤ w225675 x * dist y y' := by
  set d := dist y y'
  set K := w530770 y y + 2 * w225675 y * d + d ^ 2
  have bound : ∀ t : ℝ≥0, t * (2 * (w530770 x y - w530770 x y' - w225675 x * d)) ≤ K := by
    intro t
    have w631905 : dist (t • x) y' ≤ dist (t • x) y + d := dist_triangle (t • x) y y'
    have hsq : dist (t • x) y' ^ 2 ≤ (dist (t • x) y + d) ^ 2 := pow_le_pow_left₀ dist_nonneg w631905 2
    have w965006 : dist (t • x) y ≤ t * w225675 x + w225675 y :=
      calc dist (t • x) y ≤ w225675 (t • x) + w225675 y := dist_triangle_right _ _ _
        _ = t * w225675 x + w225675 y := by rw [w889675]
    have hd : 0 ≤ d := dist_nonneg
    have hy' : 0 ≤ w530770 y' y' := by rw [← w803044]; positivity
    have hmul : dist (t • x) y * d ≤ (t * w225675 x + w225675 y) * d := mul_le_mul_of_nonneg_right w965006 hd
    rw [add_sq, w375710 (t • x) y, w375710 (t • x) y', w335579 t x y, w335579 t x y'] at hsq
    nlinarith
  by_contra hlt
  have hpos : 0 < 2 * (w530770 x y - w530770 x y' - w225675 x * d) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (2 * (w530770 x y - w530770 x y' - w225675 x * d)))
  rw [div_lt_iff₀ hpos] at hn
  have := bound n
  push_cast at this
  linarith
theorem w266899 (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
  have h1 : dist (x ⊞ y) (x' ⊞ y) ≤ dist x x' := by
    rw [w661912 x y, w661912 x' y]
    exact w353840 y x x'
  have h2 : dist (x' ⊞ y) (x' ⊞ y') ≤ dist y y' := w353840 x' y y'
  linarith [dist_triangle (x ⊞ y) (x' ⊞ y) (x' ⊞ y')]
theorem w919409 (x y : X) : dist x (x ⊞ y) ≤ w225675 y := by
  have h := w353840 x 0 y
  rw [w360789, dist_comm (0 : X) y] at h
  exact h
theorem v990159 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have w046396 := w445646 z x y
  simp only [w375710, w335579, w760490, w666272]
  push_cast
  nlinarith
theorem w491093 : Continuous fun p : X × X => w530770 p.1 p.2 := by
  have h : (fun p : X × X => w530770 p.1 p.2) = fun p => (w225675 p.1 ^ 2 + w225675 p.2 ^ 2 - dist p.1 p.2 ^ 2) / 2 := by
    funext p
    exact w360990 p.1 p.2
  rw [h]
  fun_prop
theorem w327532 : Continuous fun p : X × X => p.1 ⊞ p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun q : X × X => dist q.1 p.1 + dist q.2 p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) (fun q => w266899 q.1 p.1 q.2 p.2) hlim
theorem w629375 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * w225675 p.2 := by
    intro q
    have := dist_triangle (q.1 • q.2) (q.1 • p.2) (p.1 • p.2)
    rwa [v039638, w800711] at this
  have hlim : Tendsto (fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * w225675 p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * w225675 p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) hle hlim
end w593988

structure w420173 (X : Type*) [w593988 X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  w952185 : ∀ a b, comb (a + b) = comb a ⊞ comb b
  w872667 : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  w538123 : ∀ a b, w530770 (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace w420173
variable {X : Type*} [w593988 X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : w420173 X ι Γ)
theorem w551830 : c.comb 0 = 0 := by
  have h := c.w872667 0 0
  rw [zero_smul, w593988.zero_smul'] at h
  exact h
theorem w350101 (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  have hsym : 2 * w530770 (c.comb a) (c.comb b) = w530770 (c.comb a) (c.comb b) + w530770 (c.comb b) (c.comb a) := by
    rw [w593988.w044525 (c.comb b) (c.comb a)]
    ring
  rw [w593988.w375710, hsym]
  simp only [c.w538123, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem w395322 : Continuous c.comb := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have w365541 : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.w350101, Real.sqrt_sq dist_nonneg]
  rw [w365541]
  have hc : Continuous fun a : ι → ℝ≥0 => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by fun_prop
  simpa using hc.tendsto b
theorem w207127 {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    w530770 (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * w530770 (c.comb (e k)) (c.comb a) := by
  simp only [c.w538123, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem w079297 {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : w420173 X κ fun k l => w530770 (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  have w081924 : ∀ a b : κ → ℝ≥0, c.comb (∑ k, (a + b) k • e k : ι → ℝ≥0) = c.comb (∑ k, a k • e k : ι → ℝ≥0) ⊞ c.comb (∑ k, b k • e k : ι → ℝ≥0) := by
    intro a b
    rw [← c.w952185]
    congr 1
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have w239453 : ∀ (t : ℝ≥0) (a : κ → ℝ≥0), c.comb (∑ k, (t • a) k • e k : ι → ℝ≥0) = t • c.comb (∑ k, a k • e k : ι → ℝ≥0) := by
    intro t a
    rw [← c.w872667]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hip : ∀ a b : κ → ℝ≥0, w530770 (c.comb (∑ k, a k • e k : ι → ℝ≥0)) (c.comb (∑ k, b k • e k : ι → ℝ≥0)) =
      ∑ k, ∑ l, (a k : ℝ) * w530770 (c.comb (e k)) (c.comb (e l)) * b l := by
    intro a b
    rw [c.w207127]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [w593988.w044525, c.w207127, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [w593988.w044525]
    ring
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k : ι → ℝ≥0), w081924, w239453, hip⟩, fun _ => rfl, fun k => ?_⟩
  simp [Pi.single_apply]
end w420173

end w357961.w075803
