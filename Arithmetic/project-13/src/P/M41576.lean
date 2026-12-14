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

theorem w609940 (V u u' : M.F) (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := w322504.w116094 h t
private theorem w522929 {N : w322504.{0} K} {d : w322504.w976979 M N} {u u' : M.F}
    (e : dist (d.w392085 u) (d.w392085 u') = dist u u') : w530770 (d.w392085 u) (d.w392085 u') = w530770 u u' := by
  rw [w530770, w530770, e, d.w785356, d.w785356]
private theorem w876305 {N : w322504.{0} K} {d : w322504.w976979 M N} {V : M.F} {V' : N.F} (w779923 : w322504.w344565 d V V')
    (u u' : M.F) (t : ℝ≥0) : w530770 (d.w392085 u) (d.w392085 (u' ⊞₂ t • V)) = w530770 (d.w392085 u) (d.w392085 u') + t * w530770 u V := by
  rw [w779923.w371982, w779923.w224517.w388871 (w779923.w990904 u') (w779923.w990904 u), w779923.w360990]
private theorem w991076 (u V : M.F) (s : ℝ≥0) : w530770 (u ⊞₂ s • V) V = w530770 u V + s * w225675 V ^ 2 := by
  obtain ⟨N, d, V', w779923⟩ := w322504.w528901 M V
  rw [← w779923.w360990, w044525, w876305 w779923, w044525, w779923.w360990, w206583]
private theorem w951019 {V u u' : M.F} (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') (s t : ℝ≥0) :
    w530770 (u ⊞₂ s • V) (u' ⊞₂ t • V) = w530770 u u' + t * w530770 u V + s * w530770 u' V + s * t * w225675 V ^ 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨N, d, V', w779923⟩ := w322504.w528901 M V
    refine (d.w572674 _ _).trans_eq ?_
    rw [w876305 w779923, w044525, w876305 w779923, w044525, w522929 (w779923.w609940 h), w991076]
    ring
  · refine le_of_eq_of_le ?_ (w839857.w867396 u (s • V) u' (t • V))
    rw [w659468, w126598, w335579, w206583, w044525 V u']
    ring
theorem w296124 (V u u' : M.F) (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have sq : w225675 ((u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V)) ^ 2 = w225675 ((u ⊞₂ u') ⊞₂ (s + t) • V) ^ 2 := by
    simp only [w909958, w951019 h, w659468, w889675, w044525 _ V, h, NNReal.coe_add]
    ring
  refine (w966426 ((sq_eq_sq₀ (w603083 _) (w603083 _)).1 sq).ge ?_).symm
  have h₁ := w839857.w867396 (u ⊞₂ u') ((s + t) • V) u (s • V)
  have h₂ := w839857.w867396 (u ⊞₂ u') ((s + t) • V) u' (t • V)
  have h₃ := w828581 u u u'
  have h₄ := w828581 u' u u'
  rw [w206583, w044525 _ (_ ⊞₂ _)] at h₃ h₄
  rw [w044525 u' u] at h₄
  rw [sq]
  simp only [w909958, w659468, w126598, w206583, w889675, w044525 _ V, h, NNReal.coe_add] at h₁ h₂ ⊢
  linarith
theorem w672475 (V u u' : M.F) (h : w530770 V (u ⊞₂ u') = w530770 V u + w530770 V u') :
    w483066 (u ⊞₂ V) (u' ⊞₂ V) = w483066 u u' := by
  obtain ⟨N, d, V', w779923⟩ := w322504.w528901 M V
  have law : ∀ x y : M.F, dist (d.w392085 x) (d.w392085 y) = dist x y → w560912.w663959 x y = w560912.w663959 (d.w392085 x) (d.w392085 y) :=
    fun x y e => (w560912.w202104 _ _ _ (w522929 e).le).symm
  have box : ∀ x, d.w392085 (x ⊞₂ V) = d.w392085 x ⊞₂ d.w392085 V := fun x => d.w939713 (w779923.w360990 x)
  have e : dist (d.w392085 (u ⊞₂ V)) (d.w392085 (u' ⊞₂ V)) = dist (u ⊞₂ V) (u' ⊞₂ V) := by
    rw [box, box, w779923.w224517.w933315 (w779923.w990904 u) (w779923.w990904 u'), w779923.w609940 h, ← w609940 V u u' h 1, one_smul]
  rw [w483066, w483066, law _ _ e, law _ _ (w779923.w609940 h), box, box]
  exact w839857.w557837 w779923.w224517 (w779923.w990904 u) (w779923.w990904 u')
theorem w493080 (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  w560912.w669387 x V s t
theorem w243425 {𝒦 w896557 : Set M.F} (w209780 : w848504 𝒦) (w258315 : w848504 w896557) (h : ∀ x ∈ 𝒦, ∀ y ∈ w896557, w530770 x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ w896557) (hy' : y' ∈ w896557) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    w530770 (x ⊞₂ y) (x' ⊞₂ y') = w530770 x x' + w530770 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨w839857.w153124 w209780 w258315 h hx hx' hy hy', w839857.w237855 w209780 w258315 h hx hx' hy hy', w839857.w854166 w209780 w258315 h hx hx' hy hy'⟩
private theorem w391843 (x x' : M.F) (a c : ℝ≥0) :
    w530770 x' (a • x ⊞₂ c • x) = w530770 x' (a • x) + w530770 x' (c • x) := by
  simp only [w224828, w659468, NNReal.coe_add, add_mul]
private theorem w509142 (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [w296124 x' _ _ (w391843 x x' a c), w224828]
theorem w717349 (x x' : M.F) : w062227 {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} where
  zero := ⟨0, 0, by simp⟩
  smul := by
    rintro c _ ⟨a, b, rfl⟩
    exact ⟨c * a, c * b, by rw [w658576, mul_smul, mul_smul]⟩
  box := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact ⟨_, _, w509142 x x' a b c d⟩
  add := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
    simp only [w509142, w951019 (w391843 x x' _ _), w126598, w659468, NNReal.coe_add]
    ring
theorem w736560 {u x x' : M.F} (h : w530770 u x = 0) (h' : w530770 u x' = 0) (h'' : w530770 u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) :
    w530770 u (a • x ⊞₂ b • x') = 0 := by
  have nonneg : ∀ c d : ℝ≥0, 0 ≤ w530770 u (c • x ⊞₂ d • x') := fun c d => by
    simpa [w659468, h, h'] using w828581 u (c • x) (d • x')
  have sum := w828581 u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [w509142, add_comm b a, ← w658576, w659468] at sum
  linarith [nonneg a b, nonneg b a, mul_nonpos_of_nonneg_of_nonpos (a + b).coe_nonneg h'']

theorem w271828 {N : w322504.{0} K} {d : w322504.w976979 M N} {Ξ : M.F} {w264715 : N.F} (h : w322504.w344565 d Ξ w264715) (x y : M.F) :
    w831518 Ξ x y = dist (d.w392085 x) (d.w392085 y) := (h.w675766 x y).symm
private theorem w621985 (Ξ x y : M.F) (t : ℝ≥0) : w831518 Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t
theorem w299084 (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (w831518 Ξ x y)) :=
  tendsto_atTop_ciInf (w627611 Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
theorem w794165 (Ξ x y : M.F) : 0 ≤ w831518 Ξ x y := le_ciInf fun _ => dist_nonneg
theorem w710531 (Ξ x y : M.F) : w831518 Ξ x y ≤ dist x y := by simpa using w621985 Ξ x y 0
theorem w226878 (Ξ x y : M.F) : w831518 Ξ x y = w831518 Ξ y x := iInf_congr fun _ => dist_comm _ _
theorem w436754 (Ξ x y z : M.F) : w831518 Ξ x z ≤ w831518 Ξ x y + w831518 Ξ y z := by
  obtain ⟨N, d, w264715, w779923⟩ := w322504.w528901 M Ξ
  simp only [w271828 w779923, dist_triangle]
theorem w550239 (Ξ x y : M.F) (c : ℝ≥0) : w831518 Ξ (c • x) (c • y) = c * w831518 Ξ x y := by
  obtain ⟨N, d, w264715, w779923⟩ := w322504.w528901 M Ξ
  simp only [w271828 w779923, d.w547964, w903466.v039638]
theorem w922032 {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : w623087 Ξ x y :=
  le_antisymm ((w621985 Ξ x y t).trans_eq (dist_eq_zero.2 h)) (w794165 Ξ x y)
private theorem w195126 {N : w322504.{0} K} {d : w322504.w976979 M N} {Ξ : M.F} {w264715 : N.F} (w779923 : w322504.w344565 d Ξ w264715)
    {x y : M.F} : w623087 Ξ x y ↔ d.w392085 x = d.w392085 y := by rw [w623087, w271828 w779923, dist_eq_zero]
theorem w623087.v008408 {Ξ x y : M.F} (h : w623087 Ξ x y) : x.v008408 = y.v008408 ∧ w225675 x = w225675 y ∧ w530770 Ξ x = w530770 Ξ y := by
  obtain ⟨N, d, w264715, w779923⟩ := w322504.w528901 M Ξ
  have e := (w195126 w779923).1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [← d.w531824, e, d.w531824]
  · rw [← d.w785356, e, d.w785356]
  · rw [w044525, ← w779923.w360990, e, w779923.w360990, w044525]
theorem w259134 {x y : M.F} : w623087 0 x y ↔ x = y := by simp [w623087, w831518]
section w441683
variable {Ξ w264715 : M.F} (w943557 : w560912.w880964 Ξ w264715)
include w943557
theorem w377324 {y y' : M.F} (hy : w560912.w746031 Ξ w264715 y) (hy' : w560912.w746031 Ξ w264715 y') : w831518 Ξ y y' = dist y y' := by
  simp only [w831518, (w943557.smul _).w933315 (w943557.w305559 hy _) (w943557.w305559 hy' _), ciInf_const]
private theorem w957423 {N : w322504.{0} K} {d : w322504.w976979 M N} {V' : N.F} (w779923 : w322504.w344565 d Ξ V') {y y' : M.F}
    (hy : w560912.w746031 Ξ w264715 y) (hy' : w560912.w746031 Ξ w264715 y') : w530770 (d.w392085 y) (d.w392085 y') = w530770 y y' :=
  w522929 ((w271828 w779923 y y').symm.trans (w377324 w943557 hy hy'))
theorem w664046 {x y u : M.F} (hy : w560912.w746031 Ξ w264715 y) (hu : w560912.w746031 Ξ w264715 u) :
    w530770 x u ≤ w530770 y u + w831518 Ξ x y * w225675 u := by
  obtain ⟨N, d, V', w779923⟩ := w322504.w528901 M Ξ
  have w994276 := w000746 (d.w392085 u) (d.w392085 x) (d.w392085 y)
  rw [w957423 w943557 w779923 hu hy, d.w785356, ← w271828 w779923, w044525 u y] at w994276
  linarith [d.w572674 u x, w044525 u x]
theorem w885876 {x x' y y' : M.F} (hy : w560912.w746031 Ξ w264715 y) (hy' : w560912.w746031 Ξ w264715 y') (h : w623087 Ξ x y) (h' : w623087 Ξ x' y') :
    w530770 x x' ≤ w530770 y y' ∧ (w530770 y y' ≤ w530770 x x' → w623087 Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V', w779923⟩ := w322504.w528901 M Ξ
  rw [w195126 w779923] at h h' ⊢
  have w403448 := w957423 w943557 w779923 hy hy'
  have e : w530770 (d.w392085 x) (d.w392085 x') = w530770 y y' := by rw [h, h', w403448]
  refine ⟨(d.w572674 x x').trans_eq e, fun le => ?_⟩
  rw [d.w939713 (le_antisymm (e.trans_le le) (d.w572674 x x')), d.w939713 w403448, h, h']
theorem w778117 {x y : ℕ → M.F} (hy : ∀ i, w560912.w746031 Ξ w264715 (y i)) (h : ∀ i, w623087 Ξ (x i) (y i)) (N : ℕ) :
    w225675 (w199037 x N) ^ 2 + w831518 Ξ (w199037 x N) (w199037 y N) ^ 2 ≤ w225675 (w199037 y N) ^ 2 := by
  obtain ⟨N', d, V', w779923⟩ := w322504.w528901 M Ξ
  have e : ∀ i, d.w392085 (x i) = d.w392085 (y i) := fun i => (w195126 w779923).1 (h i)
  have map : d.w392085 (w199037 y N) = w199037 (fun i => d.w392085 (y i)) N :=
    w438877 w943557.w651856 (fun u hu u' hu' => (w271828 w779923 u u').symm.trans (w377324 w943557 hu hu')) hy N
  have pos : (0 : ℝ) < N + 1 := by positivity
  have var := w783880 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.w392085 (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.w392085 (w199037 x N))
  have w994276 : ∑ i ∈ Finset.range (N + 1), dist (d.w392085 (w199037 x N)) (d.w392085 (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (w199037 x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← w271828 w779923]
    exact pow_le_pow_left₀ (w794165 _ _ _) (w710531 _ _ _) 2
  have hx := (w270718 x N).2.1
  have hy' := (w270718 (fun i => d.w392085 (y i)) N).2.1
  simp only [← e, d.w785356] at hy'
  simp only [e] at hy'
  rw [← w199037, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, hy', ← map, ← w271828 w779923,
    d.w785356] at var
  linarith [div_le_div_of_nonneg_right w994276 pos.le]
end w441683
theorem w723075 {Ξ V V₁ V₂ x x' : M.F} (h : w623087 Ξ x x') (o₁ : w560912.w880964 V V₁) (o₂ : w560912.w880964 V V₂)
    (k₁ : w560912.w746031 V V₁ x) (k₁' : w560912.w746031 V V₁ Ξ) (k₂ : w560912.w746031 V V₂ x') (k₂' : w560912.w746031 V V₂ Ξ) :
    w623087 (Ξ ⊞₂ V) x x' := by
  refine le_antisymm (le_of_le_of_eq (le_ciInf fun t => (w621985 _ x x' t).trans ?_) h) (w794165 _ _ _)
  rw [w658576, ← (o₁.smul t).w184614 (o₁.w305559 k₁ t) (o₁.w305559 (o₁.w426290 k₁' t) t),
    ← (o₂.smul t).w184614 (o₂.w305559 k₂ t) (o₂.w305559 (o₂.w426290 k₂' t) t)]
  simpa using w933315 (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem w855575 {a b b' : M.F} (h : w560912.w880964 a b) (h' : w560912.w880964 a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, w560912.w746031 a b (x i) ∧ w560912.w746031 a b' (x i))
    (hy : ∀ k, w560912.w746031 a b (y k) ∧ w560912.w746031 a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    w322504.w553964 (M := M) ((⨆ i, v747052.Sub.v345744 (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, v747052.Sub.v345744 (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    w322504.w553964 (M := M) ((⨆ i, v747052.Sub.v345744 (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, v747052.Sub.v345744 (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  w839857.w855575 h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end w357961.w080701
