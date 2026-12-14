module

public import P.M28661
import P.M96634
import P.M33384
import P.M72247
import P.M39748
import P.M98153
import P.M46753

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701

open w903466 v767560

variable {K : Type} [Field K] {M : w322504.{0} K}

def w831518 (Ξ x y : M.F) : ℝ := ⨅ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)

def w623087 (Ξ x y : M.F) : Prop := w831518 Ξ x y = 0

def w483066 (x y : M.F) : Measure ℝ := (w560912.w663959 x y).map fun q => q.1 - q.2

private lemma w275848 (V x : M.F) (s : ℝ≥0) : w530770 V (x ⊞₂ s • V) = w530770 V x + s * w225675 V ^ 2 := by
  have e := congrArg (fun z => w225675 z ^ 2) (w560912.w669387 x V s 1)
  simp only [w909958, w889675, w659468, mul_pow] at e
  push_cast at e
  nlinarith [w044525 V x, w044525 V (x ⊞₂ s • V)]

private lemma w282500 (x x' : M.F) (a c : ℝ≥0) :
    w530770 x' (a • x ⊞₂ c • x) = w530770 x' (a • x) + w530770 x' (c • x) := by
  rw [w224828, w659468, w659468, w659468]; push_cast; ring

private lemma w409308 {Ξ w264715 : M.F} (w943557 : w560912.w880964 Ξ w264715) {N : w322504.{0} K} {d : w322504.w976979 M N}
    {V : N.F} (w779923 : w322504.w344565 d Ξ V) {y y' : M.F} (hy : w560912.w746031 Ξ w264715 y)
    (hy' : w560912.w746031 Ξ w264715 y') :
    dist (d.w392085 y) (d.w392085 y') = dist y y' ∧ w530770 (d.w392085 y) (d.w392085 y') = w530770 y y' := by
  have hr := w779923.w609940 (w943557.w772878 hy hy')
  refine ⟨hr, ?_⟩
  have h1 := v758105 (d.w392085 y) (d.w392085 y')
  have h2 := v758105 y y'
  rw [d.w785356, d.w785356, hr] at h1
  linarith

private lemma w414507 {V u u' : M.F} (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') (t : ℝ≥0) :
    w530770 u (u' ⊞₂ t • V) = w530770 u u' + t * w530770 u V := by
  have ht : w530770 (t • V) (u ⊞₂ u') = w530770 (t • V) u + w530770 (t • V) u' := by simp [w126598, h]; ring
  have hd := w839857.w025683
    (by rw [w839857.w369543 ht]; exact w809199 _ _)
    (by rw [dist_comm]; exact w809199 u' (t • V)) (w809199 u (t • V))
  rw [v758105 u u', v758105 u (u' ⊞₂ t • V), v758105 u' (u ⊞₂ t • V),
    w909958, w909958] at hd
  linarith [w828581 u u' (t • V), w828581 u' u (t • V), w044525 u' u, w659468 t u V]

private lemma w539567 {V u u' : M.F} (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') (t : ℝ≥0) :
    (u ⊞₂ u') ⊞₂ t • V = u ⊞₂ (u' ⊞₂ t • V) := by
  have e : w530770 u (u' ⊞₂ t • V) = w530770 u u' + w530770 u (t • V) := by
    rw [w414507 h t, w659468]
  have hT : w530770 (u ⊞₂ u') (t • V) = w530770 u (t • V) + w530770 u' (t • V) := by
    rw [w659468, w659468, w659468, w044525 _ V, h, w044525 V u, w044525 V u']
    ring
  have n1 := w909958 (u ⊞₂ u') (t • V)
  have w570428 := w909958 u (u' ⊞₂ t • V)
  have hw : w225675 ((u ⊞₂ u') ⊞₂ t • V) ^ 2 = w225675 (u ⊞₂ (u' ⊞₂ t • V)) ^ 2 := by
    linarith [w909958 u u', w909958 u' (t • V)]
  refine w966426 ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 hw).le ?_
  linarith [w828581 u (u ⊞₂ u') (t • V), w828581 u u u', w828581 (u' ⊞₂ t • V) (u ⊞₂ u') (t • V),
    w828581 (u' ⊞₂ t • V) u u', w828581 u' u' (t • V), w828581 (t • V) u' (t • V), w206583 u,
    w044525 ((u ⊞₂ u') ⊞₂ t • V) u, w044525 ((u ⊞₂ u') ⊞₂ t • V) (u' ⊞₂ t • V),
    w044525 (u' ⊞₂ t • V) u, w044525 (u' ⊞₂ t • V) u', w044525 (u' ⊞₂ t • V) (t • V),
    w044525 (t • V) u', w206583 u', w206583 (t • V), w909958 u u', w909958 u' (t • V)]

private lemma w104196 {V u u' : M.F} (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') (t : ℝ≥0) :
    w530770 V (u ⊞₂ (u' ⊞₂ t • V)) = w530770 V u + w530770 V (u' ⊞₂ t • V) := by
  rw [← w539567 h t, w275848, w275848, h]; ring

private lemma w723466 {V u u' : M.F} (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have h' : w530770 V (u' ⊞₂ u) = w530770 V u' + w530770 V u := by rw [w661912, h, add_comm]
  have h'' : w530770 V ((u ⊞₂ s • V) ⊞₂ u') = w530770 V (u ⊞₂ s • V) + w530770 V u' := by
    rw [w661912, add_comm]; exact w104196 h' s
  rw [← w539567 h'' t, w661912 (u ⊞₂ s • V) u', ← w539567 h' s,
    w661912 u' u, w560912.w669387]

private lemma w742735 {V u u' : M.F} (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') (s t : ℝ≥0) :
    w530770 (u ⊞₂ s • V) (u' ⊞₂ t • V) = w530770 u u' + t * w530770 u V + s * w530770 u' V + s * t * w225675 V ^ 2 := by
  have hy : w530770 V ((u' ⊞₂ t • V) ⊞₂ u) = w530770 V (u' ⊞₂ t • V) + w530770 V u := by
    rw [w661912, add_comm, w104196 h]
  rw [w044525, w414507 hy s, w044525 _ u, w414507 h t,
    w044525 (u' ⊞₂ t • V) V, w275848 V u' t, w044525 V u']
  ring

private lemma w855978 (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [w723466 (w282500 x x' a c), w224828]

private lemma w047307 (x x' : M.F) (a b c d : ℝ≥0) : w530770 (a • x ⊞₂ b • x') (c • x ⊞₂ d • x') =
    a * c * w225675 x ^ 2 + (a * d + b * c) * w530770 x x' + b * d * w225675 x' ^ 2 := by
  rw [w742735 (w282500 x x' a c), w335579, w126598, w126598, w206583]; ring

theorem w609940 (V u u' : M.F) (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := w322504.w116094 h t

theorem w296124 (V u u' : M.F) (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := w723466 h s t

theorem w672475 (V u u' : M.F) (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') :
    w483066 (u ⊞₂ V) (u' ⊞₂ V) = w483066 u u' := by
  obtain ⟨N, d, V', hg⟩ := w322504.w528901 M V
  have key {x y : M.F} (e : w530770 V (x ⊞₂ y) = w530770 V x + w530770 V y) :
      w560912.w663959 (d.w392085 x) (d.w392085 y) = w560912.w663959 x y := by
    refine w560912.w202104 _ _ _ (le_of_eq ?_)
    change w530770 (d.w392085 x) (d.w392085 y) = w530770 x y
    simp only [w530770, w322504.w976979.w785356, hg.w609940 e]
  have e2 : w530770 V ((u ⊞₂ (1 : ℝ≥0) • V) ⊞₂ (u' ⊞₂ (1 : ℝ≥0) • V)) =
      w530770 V (u ⊞₂ (1 : ℝ≥0) • V) + w530770 V (u' ⊞₂ (1 : ℝ≥0) • V) := by
    rw [w723466 h, w275848, w275848,
      w275848, h]; push_cast; ring
  unfold w483066
  rw [← one_smul ℝ≥0 V, ← key e2, hg.w371982, hg.w371982, one_smul,
    w839857.w557837 hg.w224517 (hg.w990904 u) (hg.w990904 u'), key h]

theorem w493080 (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  w560912.w669387 x V s t

theorem w243425 {𝒦 w896557 : Set M.F} (w209780 : w848504 𝒦) (w258315 : w848504 w896557)
    (h : ∀ x ∈ 𝒦, ∀ y ∈ w896557, w530770 x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ w896557) (hy' : y' ∈ w896557) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    w530770 (x ⊞₂ y) (x' ⊞₂ y') = w530770 x x' + w530770 y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨w839857.w153124 w209780 w258315 h hx hx' hy hy', w839857.w237855 w209780 w258315 h hx hx' hy hy',
    w839857.w854166 w209780 w258315 h hx hx' hy hy'⟩

theorem w717349 (x x' : M.F) : w062227 {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} := by
  refine ⟨⟨0, 0, by simp [w360789]⟩,
    fun c _ ⟨a, b, h⟩ => ⟨c * a, c * b, by rw [h, w658576, mul_smul, mul_smul]⟩,
    fun _ ⟨a, b, h⟩ _ ⟨c, d, h'⟩ => ⟨a + c, b + d, by rw [h, h', w855978]⟩, ?_⟩
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
  rw [w855978, w047307, w047307, w047307]; push_cast; ring

theorem w736560 {u x x' : M.F} (h : w530770 u x = 0) (h' : w530770 u x' = 0)
    (h'' : w530770 u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) : w530770 u (a • x ⊞₂ b • x') = 0 := by
  have lo (c d : ℝ≥0) : 0 ≤ w530770 u (c • x ⊞₂ d • x') :=
    (by simp [w659468, h, h'] : (0 : ℝ) = _).trans_le (w828581 u _ _)
  have e := w855978 x x' a b b a
  rw [add_comm b a, ← w658576] at e
  have up := w828581 u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [e, w659468] at up
  nlinarith [lo a b, lo b a, (a + b).coe_nonneg]

theorem w271828 {N : w322504.{0} K} {d : w322504.w976979 M N} {Ξ : M.F} {w264715 : N.F}
    (h : w322504.w344565 d Ξ w264715) (x y : M.F) : w831518 Ξ x y = dist (d.w392085 x) (d.w392085 y) := by
  rw [h.w675766]; rfl

private theorem w886905 (Ξ x y : M.F) (t : ℝ≥0) :
    w831518 Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem w299084 (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (w831518 Ξ x y)) :=
  tendsto_atTop_ciInf (w627611 Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

theorem w794165 (Ξ x y : M.F) : 0 ≤ w831518 Ξ x y := Real.iInf_nonneg fun _ => dist_nonneg

theorem w710531 (Ξ x y : M.F) : w831518 Ξ x y ≤ dist x y := by
  simpa [w903466.zero_smul', w903466.w360789] using w886905 Ξ x y 0

theorem w226878 (Ξ x y : M.F) : w831518 Ξ x y = w831518 Ξ y x := by simp only [w831518, dist_comm]

theorem w436754 (Ξ x y z : M.F) : w831518 Ξ x z ≤ w831518 Ξ x y + w831518 Ξ y z := by
  obtain ⟨_, _, _, g⟩ := w322504.w528901 M Ξ
  simpa only [w271828 g] using dist_triangle _ _ _

theorem w550239 (Ξ x y : M.F) (c : ℝ≥0) : w831518 Ξ (c • x) (c • y) = c * w831518 Ξ x y := by
  obtain ⟨_, d, _, g⟩ := w322504.w528901 M Ξ
  simp only [w271828 g, d.w547964, w903466.w889043]

theorem w922032 {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : w623087 Ξ x y :=
  le_antisymm (by simpa [h] using w886905 Ξ x y t) (w794165 Ξ x y)

theorem w623087.v008408 {Ξ x y : M.F} (h : w623087 Ξ x y) :
    x.v008408 = y.v008408 ∧ w225675 x = w225675 y ∧ w530770 Ξ x = w530770 Ξ y := by
  obtain ⟨N, d, w264715, hg⟩ := w322504.w528901 M Ξ
  have w107372 : d.w392085 x = d.w392085 y := dist_eq_zero.mp ((w271828 hg x y).symm.trans h)
  refine ⟨by rw [← d.w531824 x, ← d.w531824 y, w107372],
    by rw [← d.w785356 x, ← d.w785356 y, w107372], ?_⟩
  rw [w903466.w044525, ← hg.w360990 x, w107372, hg.w360990 y, w903466.w044525]

theorem w259134 {x y : M.F} : w623087 0 x y ↔ x = y := by
  simp only [w623087, w831518, w903466.v171606, w903466.w360789, ciInf_const, dist_eq_zero]

section w441683

variable {Ξ w264715 : M.F} (w943557 : w560912.w880964 Ξ w264715)

include w943557

theorem w377324 {y y' : M.F} (hy : w560912.w746031 Ξ w264715 y) (hy' : w560912.w746031 Ξ w264715 y') :
    w831518 Ξ y y' = dist y y' := by
  obtain ⟨N, d, V, w779923⟩ := w322504.w528901 M Ξ
  exact (w271828 w779923 y y').trans (w409308 w943557 w779923 hy hy').1

theorem w664046 {x y u : M.F} (hy : w560912.w746031 Ξ w264715 y) (hu : w560912.w746031 Ξ w264715 u) :
    w530770 x u ≤ w530770 y u + w831518 Ξ x y * w225675 u := by
  obtain ⟨N, d, V, w779923⟩ := w322504.w528901 M Ξ
  have h := w000746 (d.w392085 u) (d.w392085 x) (d.w392085 y)
  rw [w044525 (d.w392085 u), w044525 (d.w392085 u), d.w785356, ← w271828 w779923,
    (w409308 w943557 w779923 hy hu).2] at h
  nlinarith [d.w572674 x u]

theorem w885876 {x x' y y' : M.F} (hy : w560912.w746031 Ξ w264715 y) (hy' : w560912.w746031 Ξ w264715 y')
    (h : w623087 Ξ x y) (h' : w623087 Ξ x' y') :
    w530770 x x' ≤ w530770 y y' ∧ (w530770 y y' ≤ w530770 x x' → w623087 Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V, w779923⟩ := w322504.w528901 M Ξ
  have ex := dist_eq_zero.1 ((w271828 w779923 x y).symm.trans h)
  have ex' := dist_eq_zero.1 ((w271828 w779923 x' y').symm.trans h')
  have hk := (w409308 w943557 w779923 hy hy').2
  have hp : w530770 x x' ≤ w530770 y y' := by simpa [ex, ex', hk] using d.w572674 x x'
  refine ⟨hp, fun w112245 => (w271828 w779923 _ _).trans ?_⟩
  rw [d.w939713 (by rw [ex, ex', hk]; exact le_antisymm w112245 hp), d.w939713 hk, ex, ex', dist_self]

theorem w778117 {x y : ℕ → M.F} (hy : ∀ i, w560912.w746031 Ξ w264715 (y i))
    (h : ∀ i, w623087 Ξ (x i) (y i)) (N : ℕ) :
    w225675 (w199037 x N) ^ 2 + w831518 Ξ (w199037 x N) (w199037 y N) ^ 2 ≤ w225675 (w199037 y N) ^ 2 := by
  obtain ⟨N', d, V', w779923⟩ := w322504.w528901 M Ξ
  have e i : d.w392085 (x i) = d.w392085 (y i) := dist_eq_zero.1 ((w271828 w779923 _ _).symm.trans (h i))
  have hm : d.w392085 (w199037 y N) = w199037 (fun i => d.w392085 (y i)) N :=
    w438877 w943557.w651856
      (fun u hu u' hu' => (w271828 w779923 u u').symm.trans (w377324 w943557 hu hu')) hy N
  have hN : (0 : ℝ) < N + 1 := by positivity
  have sp := w783880 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.w392085 (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.w392085 (w199037 x N))
  have le : ∑ i ∈ Finset.range (N + 1), dist (d.w392085 (w199037 x N)) (d.w392085 (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (w199037 x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← w271828 w779923]
    exact pow_le_pow_left₀ (w794165 _ _ _) (w710531 _ _ _) 2
  have w986635 := (w270718 x N).2.1
  have w419095 := (w270718 (fun i => d.w392085 (y i)) N).2.1
  simp only [← e, d.w785356] at w419095
  simp only [e] at w419095
  rw [← w199037, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, w419095, ← hm,
    ← w271828 w779923, d.w785356] at sp
  linarith [div_le_div_of_nonneg_right le hN.le]

end w441683

theorem w723075 {Ξ V V₁ V₂ x x' : M.F} (h : w623087 Ξ x x') (o₁ : w560912.w880964 V V₁)
    (o₂ : w560912.w880964 V V₂) (k₁ : w560912.w746031 V V₁ x) (k₁' : w560912.w746031 V V₁ Ξ) (k₂ : w560912.w746031 V V₂ x')
    (k₂' : w560912.w746031 V V₂ Ξ) : w623087 (Ξ ⊞₂ V) x x' := by
  have e : ∀ {W z}, w560912.w880964 V W → w560912.w746031 V W z → w560912.w746031 V W Ξ → ∀ t : ℝ≥0,
      z ⊞₂ t • (Ξ ⊞₂ V) = (z ⊞₂ t • Ξ) ⊞₂ t • V := fun o hz w943557 t => by
    rw [w658576]
    exact ((o.smul t).w184614 (o.w305559 hz t) (o.w305559 (o.w426290 w943557 t) t)).symm
  refine le_antisymm ((ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ fun t => ?_).trans_eq
    (h : w831518 Ξ x x' = 0)) (w794165 _ _ _)
  simpa [e o₁ k₁ k₁', e o₂ k₂ k₂'] using w933315 (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem w855575 {a b b' : M.F} (h : w560912.w880964 a b) (h' : w560912.w880964 a b') {ρ κ κ' : Type}
    [Fintype ρ] [Fintype κ] [Fintype κ'] (x : κ → M.F) (y : κ' → M.F)
    (hx : ∀ i, w560912.w746031 a b (x i) ∧ w560912.w746031 a b' (x i))
    (hy : ∀ k, w560912.w746031 a b (y k) ∧ w560912.w746031 a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    w322504.w553964 (M := M) ((⨆ i, v747052.Sub.v345744 (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, v747052.Sub.v345744 (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    w322504.w553964 (M := M) ((⨆ i, v747052.Sub.v345744 (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, v747052.Sub.v345744 (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  w839857.w855575 h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end w357961.w080701
