import Mathlib

set_option autoImplicit false
noncomputable section
namespace w957154.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [MeasurableSpace Y]
abbrev v460876 (ι : Type) := Matrix ι ι ℝ
instance : MeasurableSpace (v460876 ι) := borel _
instance : BorelSpace (v460876 ι) := ⟨rfl⟩
def v593690 (w : ι → ℝ) (A : v460876 ι) : Prop := IsUnit A ∧ ∀ i j, A i j ≠ 0 → w i = w j
def w856118 (w : ι → ℝ) (X : v460876 ι) : Prop := ∀ i j, X i j ≠ 0 → w j < w i
def w269636 (w : ι → ℝ) (t : ℝ) : v460876 ι := Matrix.diagonal fun i => Real.exp (t * w i)
def w692588 (T : Y → Y) (A : Y → v460876 ι) : ℕ → Y → v460876 ι
  | 0, _ => 1
  | n + 1, y => A (T^[n] y) * w692588 T A n y
def v665907 (P : Measure Y) (T : Y → Y) (w : ι → ℝ) (A : Y → v460876 ι) : Prop :=
  Measurable A ∧ (∀ᵐ y ∂P, v593690 w (A y)) ∧ ∀ ε > (0 : ℝ), ∃ C : Y → ℝ, Measurable C ∧ ∀ᵐ y ∂P, ∀ n : ℕ,
    ‖w269636 w (-n) * w692588 T A n y‖ + ‖(w692588 T A n y)⁻¹ * w269636 w n‖ ≤ C y * C (T^[n] y) * Real.exp (ε * n)
def w980634 (P : Measure Y) (A : Y → v460876 ι) : Prop := Integrable (fun y => Real.log (1 + ‖A y‖ + ‖(A y)⁻¹‖)) P
def w780004 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Y → Submodule ℝ F) : Prop := ∀ c, Measurable fun y => infDist c (v y : Set F)

def w763814 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → v460876 ι) (v : Y → Submodule ℝ (ι → ℝ)), MeasurePreserving T P P → v665907 P T w A → w780004 v →
    (∀ᵐ y ∂P, v (T y) ≤ (v y).map (A y).mulVecLin) → ∀ᵐ y ∂P, (v y).map (A y).mulVecLin = v (T y) ∧ ∀ t, (v y).map (w269636 w t).mulVecLin = v y
def w230323 : Prop := ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (P : Measure Y) [IsFiniteMeasure P] (F : Y → ℕ → ℝ) (G : Set Y),
  Measurable F → (∀ᵐ y ∂P, y ∈ G) → ∀ η > (0 : ENNReal), ∃ K ⊆ G, MeasurableSet K ∧ P Kᶜ ≤ η ∧ IsCompact (F '' K)
def w220639 : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Y : Type) [MeasurableSpace Y]
  (f : ℕ → Y → F →ₗ[ℝ] ℝ), (∀ i c, Measurable fun y => f i y c) → w780004 fun y => ⨅ i, LinearMap.ker (f i y)
def w299484 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → v460876 ι), Ergodic T P → v665907 P T w A →
    (Integrable (fun y => Real.log (1 + ‖A y‖)) P ∨ Integrable (fun y => Real.log (1 + ‖(A y)⁻¹‖)) P) → w980634 P A

def v930430 (T : Y ≃ᵐ Y) (A : Y → v460876 ι) : ℤ → Y → v460876 ι
  | .ofNat n, y => w692588 T A n y
  | .negSucc n, y => (w692588 T A (n + 1) (T.symm^[n + 1] y))⁻¹
def w174531 (T : Y ≃ᵐ Y) : ℤ → Y → Y
  | .ofNat n => T^[n]
  | .negSucc n => T.symm^[n + 1]
def w265480 (T : Y ≃ᵐ Y) (A : Y → v460876 ι) (χ : ℝ) (y : Y) (v : ι → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, ‖(v930430 T A n y).mulVec v‖ ≤ C * Real.exp (χ * n + ε * |(n : ℝ)|)
def w119941 (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → v460876 ι) : Prop := Ergodic T P ∧ Measurable A ∧ (∀ y, IsUnit (A y)) ∧ w980634 P A
def w565168 (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → v460876 ι) (w : ι → ℝ) (Z : Y → v460876 ι) : Prop :=
  Measurable Z ∧ ∀ᵐ y ∂P, IsUnit (Z y) ∧ v593690 w ((Z (T y))⁻¹ * A y * Z y) ∧ ∀ i, w265480 T A (w i) y fun j => Z y j i
def Sub (P : Measure Y) (T : Y → Y) (a : ℕ → Y → ℝ) (χ : ℝ) : Prop := (∀ n, Measurable (a n) ∧ Integrable (a n) P) ∧ (∀ y, a 0 y = 0) ∧
  (∀ k n y, a (k + n) y ≤ a k y + a n (T^[k] y)) ∧ Tendsto (fun n : ℕ => (∫ y, a n y ∂P) / n) atTop (𝓝 χ)
def w912768 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → v460876 ι), w119941 P T A → ∃ w Z, w565168 P T A w Z
def w740706 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (T : Y ≃ᵐ Y) (A : Y → v460876 ι), (∀ y, IsUnit (A y)) →
  (∀ k n y, w174531 T (k + n) y = w174531 T n (w174531 T k y) ∧ v930430 T A (k + n) y = v930430 T A n (w174531 T k y) * v930430 T A k y ∧ IsUnit (v930430 T A n y)) ∧
  (Measurable A → ∀ n, Measurable (v930430 T A n) ∧ Measurable fun y => (A y)⁻¹)
def w899769 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable f P → ∀ᵐ y ∂P, Tendsto (fun n : ℕ => birkhoffSum T f n y / n) atTop (𝓝 (∫ y, f y ∂P))
def w129277 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable (fun y => f (T y) - f y) P → ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, |f (w174531 T n y)| ≤ C + ε * |(n : ℝ)|
def w507391 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, Ergodic T P → Sub P T a χ →
  ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, a n y ≤ C + (χ + ε) * n
def w220669 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, MeasurePreserving T P P → Sub P T a χ →
  0 < χ → P {y | ∃ᶠ n in atTop, ∀ k ≤ n, a (n - k) (T^[k] y) ≤ a n y} ≠ 0
def w240200 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ p : Submodule ℝ (ι → ℝ) → v460876 ι,
  (∀ v, (p v).transpose = p v ∧ p v * p v = p v ∧ LinearMap.range (p v).mulVecLin = v ∧ (p v).trace = Module.finrank ℝ v) ∧
  (∀ (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (ι → ℝ)), w780004 v ↔ Measurable fun y => p (v y)) ∧
  ∃ c : ℝ, ∀ (g : v460876 ι) v v', IsUnit g → ‖p (v.map g.mulVecLin) - p (v'.map g.mulVecLin)‖ ≤ c * ‖g‖ * ‖g⁻¹‖ * ‖p v - p v'‖
def w178900 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (B : ℕ → Y → v460876 ι) (v : Y → Submodule ℝ (ι → ℝ)),
  (∀ k, Measurable (B k)) → (∀ y u, u ∈ v y ↔ Summable fun k => ‖(B k y).mulVec u‖ ^ 2) → w780004 v
def w492855 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
  (T : Y ≃ᵐ Y) (A : Y → v460876 ι), w119941 P T A → ∃ (χ : ℝ) (k : ℕ) (v : Y → Submodule ℝ (ι → ℝ)), 0 < k ∧ w780004 v ∧ ∀ᵐ y ∂P, Module.finrank ℝ (v y) = k ∧
    (v y).map (A y).mulVecLin = v (T y) ∧ (∀ u ∈ v y, w265480 T A χ y u) ∧ ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, ‖(v930430 T A (-n) y)⁻¹‖ ≤ C * Real.exp ((χ + ε) * n)
def w662694 : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (Fin k ⊕ Fin l → ℝ)), w780004 v →
  ∃ (M : Y → v460876 (Fin k ⊕ Fin l)) (c : ℝ), Measurable M ∧ ∀ y, IsUnit (M y) ∧ ‖M y‖ + ‖(M y)⁻¹‖ ≤ c ∧
    (Module.finrank ℝ (v y) = k → ∀ u, (M y).mulVec u ∈ v y ↔ ∀ i, u (.inr i) = 0)
def w616915 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → v460876 ι) (χ : ℝ), w119941 P T A → (∀ᵐ y ∂P, ∀ u, w265480 T A χ y u) →
    ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ k n : ℤ, ‖v930430 T A n (w174531 T k y)‖ ≤ C * Real.exp (χ * n + ε * (|(n : ℝ)| + |(k : ℝ)|))
def w053719 : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (A : Y → v460876 (Fin k ⊕ Fin l))
  (χ : ℝ) w Z, w119941 P T A → (∀ y, (A y).toBlocks₂₁ = 0) → w119941 P T (fun y => (A y).toBlocks₁₁) → w119941 P T (fun y => (A y).toBlocks₂₂) →
    (∀ᵐ y ∂P, ∀ u, w265480 T (fun y => (A y).toBlocks₁₁) χ y u) → w565168 P T (fun y => (A y).toBlocks₂₂) w Z → (∀ i, w i ≤ χ) →
    ∃ Z', w565168 P T A (Sum.elim (fun _ => χ) w) Z'
def w116595 : Prop := w740706 → w492855 → w662694 → w053719 → w912768
def w127295 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → v460876 ι) w Z, MeasurePreserving T P P → Measurable A → (∀ y, IsUnit (A y)) → w565168 P T A w Z →
    v665907 P T w (fun y => (Z (T y))⁻¹ * A y * Z y) ∧ ∀ᵐ y ∂P, ∀ χ u, w265480 T A χ y ((Z y).mulVec u) ↔ ∀ i, u i ≠ 0 → w i = χ

end w957154.G
