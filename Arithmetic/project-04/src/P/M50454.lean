import P.M83139

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v028199
open w772194 (v506607 w142498)

def w033045 : Prop := ∀ (M ι : Type) [AddCommGroup M] [Module ℂ M] [Fintype ι] (T : ι → Module.End ℂ M)
  (A : Submodule ℂ M), (∀ i j, Commute (T i) (T j)) → (∀ q, (∀ i, T i q = 0) → q = 0) → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ q ∈ A, (∑ i, w i • T i) q = 0 → q = 0

def v334149 : Prop := ∀ (R ι : Type) [CommRing R] [Algebra ℂ R] [Fintype ι] (W : ι → R) (H A : Submodule ℂ R)
  (E : ℕ → Submodule ℂ R), (∀ i, ∀ g ∈ H, W i * g ∈ H) → (∀ m i, ∀ g ∈ E m, W i * g ∈ E (m + 1)) →
  (∀ m, ∀ g ∈ H, (∀ i, W i * g ∈ E (m + 1)) → g ∈ E m) → A ≤ H → A.FG →
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, MvPolynomial.eval w P ≠ 0 →
      ∀ g ∈ A, (∑ i, w i • W i) * g ∈ E 1 → g ∈ E 0

def w355576 : Prop := ∀ (n : ℕ) (G : v506607 (n + 1) → ℝ≥0∞), Measurable G → ∫⁻ z, G z < ⊤ → ∀ᵐ a : v506607 (n + 1),
  ∫⁻ z : v506607 n, G (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) * ENNReal.ofReal (1 + w142498 z) < ⊤

def w356803 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (g : X → ℝ≥0∞), U.w169128 →
  ContinuousOn g U.Ω → U.v296260 g < ⊤ → ∀ᵐ a : v506607 (n + 1),
    (U.slice a).v296260 (fun x => g x * ENNReal.ofReal (1 + w142498 ((U.slice a).p x))) < ⊤

def v083320 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (φ : X → ℝ), U.w169128 →
  U.w021741 φ → ∃ χ, U.w021741 χ ∧ ∀ a g, U.w750543 g → (∀ x ∉ U.Ω, g x = 0) → U.v489398 a * g ∈ U.v179057 φ → g ∈ U.v832321 χ

def w232178 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (B : X → ℝ) (m : ℕ),
  U.w169128 → U.w026923 B → 1 ≤ m → ∀ᵐ a : v506607 (n + 1), dim (U.v179057 (B + ((m + 1 : ℕ) : ℝ) • U.α)) =
    dim (U.v179057 (B + (m : ℝ) • U.α)) + dim ((U.slice a).v179057 (B + (m : ℝ) • (U.slice a).α))

def w689394 : Prop := ∀ (X : Type) [TopologicalSpace X] (U : w166840 X 0) (φ : X → ℝ), U.w169128 →
  dim (U.v179057 φ) = U.v957260

def w038964 (F : ℂ → ℂ) (ν : ℤ) : Prop := ∃ c : ℝ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖F s‖ ≤ c * ‖s‖ ^ ν

def w807118 {X ι : Type} [TopologicalSpace X] (C : w166840 X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (ν : ι → ℤ) (m : ℤ) : Set (X → ℂ) :=
  {f | C.w750543 f ∧ (∀ x ∉ C.Ω, f x = 0) ∧ ∀ i, w038964 (f ∘ σ i) (ν i - (β i).elim (m * e i) fun _ => 0)}

def w746342 (β : Option ℂ) (e : ℕ) : ℤ := β.elim (-(e + 1)) fun _ => e - 1

def w015050 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : w166840 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (φ : X → ℝ), C.w169128 → C.w038698 β e σ r → ContinuousOn φ C.Ω →
  (∀ a : Fin k → ℝ, (∀ i, w253765 (σ i) φ (a i)) →
    (C.v296260 (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ ↔ ∀ i, -1 < a i + w746342 (β i) (e i))) ∧
  ∀ (a : Fin k → ℤ) (m : ℕ), (∀ i, w253765 (σ i) φ (a i)) →
    C.v179057 (φ + (m : ℝ) • C.α) = w807118 C β e σ (fun i => a i - w746342 (β i) (e i)) m

def w095931 : Prop := ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (t : Module.End ℂ M) (F : ℤ → Submodule ℂ M)
  (ρ : ℕ), Monotone F → (∀ m f, t f ∈ F (m + 1) ↔ f ∈ F m) → (∃ m, F m = ⊥) → (∀ f, ∃ m, f ∈ F m) →
  (∀ m, (F m).FG ∧ Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + ρ) →
    ∃ (k : ℕ) (b : Fin k → M) (w : Fin k → ℤ), k ≤ ρ ∧ (∀ i, b i ∈ F (w i)) ∧
      LinearIndependent ℂ (fun z : Fin k × ℕ => (t ^ z.2) (b z.1)) ∧
      ∀ m, F m = Submodule.span ℂ {f | ∃ (i : Fin k) (j : ℕ), w i + j ≤ m ∧ f = (t ^ j) (b i)}

def w000456 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (e : ι → ℕ) (ν : ι → ℤ)
  (F : κ → ι → ℂ → ℂ), (∀ i, 0 < e i) → Fintype.card κ = ∑ i, e i →
  (∀ a i, w038964 (F a i) (ν i) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (F a i) s) →
  (∀ c : κ → ℂ, (∀ i, w038964 (∑ a, c a • F a i) (ν i + e i)) → c = 0) → ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun u : ℂ => (Matrix.of fun a b => ∑ i, ∑ᶠ s ∈ {s : ℂ | s ^ e i = u}, F a i s * F b i s).det /
      u ^ (∑ i, (2 * ν i + e i - 1))) (𝓝[≠] 0) (𝓝 c)

def w899838 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : w166840 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.w169128 → C.w038698 β e σ r →
  ∃ (b : Fin C.v957260 → X → ℂ) (w : Fin C.v957260 → ℤ), (∀ a, b a ∈ w807118 C β e σ ν (w a)) ∧
    (∀ᶠ m : ℕ in atTop, (dim (w807118 C β e σ ν m) : ℤ) = ∑ a, (m - w a + 1)) ∧ ∀ c : Fin C.v957260 → ℂ,
      (∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → (∀ x ∈ C.v288850 ξ, ∑ a, c a * b a x = 0) → c = 0) ∧
      (∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ = 0 →
        (∀ i, β i = some z → w038964 (∑ a, c a • (b a ∘ σ i)) (ν i + e i)) → c = 0) ∧
      ((∀ i, β i = none → w038964 (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s)) (ν i + e i)) → c = 0)

def w023844 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : w166840 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (ν : Fin k → ℤ), C.w169128 → C.w038698 β e σ r → ∀ᶠ m : ℕ in atTop,
    2 * (dim (w807118 C β e σ ν m) : ℤ) = 2 * (m + 1) * C.v957260 - ∑ i, (2 * ν i + e i - 1)

def w888288 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : w166840 X 1) (k : ℕ) (β : Fin k → Option ℂ)
  (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ) (B : X → ℝ) (m : ℕ), C.w169128 → C.w038698 β e σ r → C.w026923 B → 1 ≤ m →
    2 * (dim (C.v179057 (B + (m : ℝ) • C.α)) : ℝ) = 2 * m * C.v957260 + 2 * C.v838020 B + ∑ i, (w746342 (β i) (e i) : ℝ)

def w457334 : Prop := w033045 → v334149

def w047353 : Prop := v602443 → v334149 → v190726

def w243556 : Prop := v602443 → v780435

def w507689 : Prop := v602443 → w355576 → w356803

def w145585 : Prop := v602443 → v083320

def w494023 : Prop := v602443 → v938478 → v334149 → v780435 → w356803 → v083320 → w232178

def w322523 : Prop := v602443 → w689394

def w531861 : Prop := v602443 → w232178 → w684909

def w940314 : Prop := v602443 → w356803 → w038216

def w396290 : Prop := v602443 → w558446 → v692762

def w341683 : Prop := v602443 → w015050

def w357736 : Prop := v602443 → v692762 → w095931 → w899838

def w565674 : Prop := v602443 → w000456 → w899838 → w023844

def w907308 : Prop := v602443 → w232178 → w689394 → w015050 → w023844 → w888288

def w349308 : Prop := v602443 → w888288 → w870793

def w819936 : Prop := v602443 → w015050 → w888288 → v126221

structure w836271 : Prop where
  w368518 : w033045
  w407313 : w355576
  w142007 : w095931
  w108954 : w000456
  saturation : w457334
  w409798 : w047353
  w112022 : w243556
  w632355 : w507689
  w000383 : w145585
  w490126 : w494023
  pointCount : w322523
  w474804 : w531861
  w437038 : w940314
  separation : w396290
  w085301 : w341683
  w019635 : w357736
  w662350 : w565674
  w134671 : w907308
  w263489 : w349308
  adjunction : w819936

theorem w836271.top (s : w836271) (l : v602443) (x : v938478) (p : w558446) :
    w624524 := by
  have saturation := s.saturation s.w368518
  have w409798 := s.w409798 l saturation
  have w112022 := s.w112022 l
  have w632355 := s.w632355 l s.w407313
  have w000383 := s.w000383 l
  have w490126 := s.w490126 l x saturation w112022 w632355 w000383
  have pointCount := s.pointCount l
  have w474804 := s.w474804 l w490126
  have w437038 := s.w437038 l w632355
  have separation := s.separation l p
  have w085301 := s.w085301 l
  have w019635 := s.w019635 l separation s.w142007
  have w662350 := s.w662350 l s.w108954 w019635
  have w134671 := s.w134671 l w490126 pointCount w085301 w662350
  have w263489 := s.w263489 l w134671
  have adjunction := s.adjunction l w085301 w134671
  exact ⟨w409798, w112022, w474804, w437038, w263489, adjunction, separation⟩

end w439130.w705092.v028199
