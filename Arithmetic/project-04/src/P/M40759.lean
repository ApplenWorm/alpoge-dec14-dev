import P.M11240

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace w439130.w705092
open w772194 (v506607 w142498)

structure w166840 (X : Type) (n : ℕ) where
  Ω : Set X
  p : X → v506607 n
  Δ : MvPolynomial (Fin n) ℂ

def dim {X : Type} (A : Set (X → ℂ)) : ℕ := Module.finrank ℂ (Submodule.span ℂ A)

def v728589 {X ι : Type} [Fintype ι] (W : ι → X → ℂ) (x : X) : ℝ := w142498 fun i => W i x

namespace w166840
variable {X X' : Type} {n : ℕ} (U : w166840 X n)

def v288850 (ξ : v506607 n) : Set X := U.Ω ∩ U.p ⁻¹' {ξ}

def v957260 : ℕ := ⨆ ξ, (U.v288850 ξ).ncard

def α (x : X) : ℝ := Real.log (1 + w142498 (U.p x))

def v296260 (g : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ξ, ∑' x : U.v288850 ξ, g x

def Le (φ ψ : X → ℝ) : Prop := ∃ C, ∀ x ∈ U.Ω, φ x ≤ ψ x + C

def pull (π : X' → X) : w166840 X' n := ⟨π ⁻¹' U.Ω, U.p ∘ π, U.Δ⟩

def v434556 {ι : Type} [Fintype ι] (g : ι → X → ℂ) (c : ℝ) (m : ℕ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (v728589 g x) ^ (-c) * ENNReal.ofReal ((1 + w142498 (U.p x)) ^ m)⁻¹

def slice (U : w166840 X (n + 1)) (a : v506607 (n + 1)) : w166840 X n where
  Ω := {x ∈ U.Ω | U.p x 0 = a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ}
  p x := Fin.tail (U.p x)
  Δ := MvPolynomial.aeval (Fin.cons (MvPolynomial.C (a 0) + ∑ i : Fin n, MvPolynomial.C (a i.succ) * MvPolynomial.X i)
    MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℂ) U.Δ

def v532100 (U : w166840 X (n + 1)) (L : v506607 (n + 1) × v506607 (n + 1)) : w166840 X 1 where
  Ω := {x ∈ U.Ω | U.p x = L.1 + U.p x (Fin.last n) • L.2}
  p x _ := U.p x (Fin.last n)
  Δ := MvPolynomial.aeval (fun i => MvPolynomial.C (L.1 i) + MvPolynomial.C (L.2 i) * MvPolynomial.X 0) U.Δ

def w580764 (C : w166840 X 1) (φ : X → ℝ) (δ : ℝ) : Prop := ∃ (a : ℂ →₀ ℝ) (c : ℝ), ∀ s : v506607 1,
  MvPolynomial.eval s C.Δ ≠ 0 → s 0 ∉ a.support → |∑ᶠ x ∈ C.v288850 s, φ x -
    (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + w142498 s)| ≤ c

def v838020 (C : w166840 X 1) (φ : X → ℝ) : ℝ := sSup {δ | C.w580764 φ δ}

variable [TopologicalSpace X] [TopologicalSpace X']

def w169128 : Prop := U.Δ ≠ 0 ∧ (∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) ∧
  IsCoveringMapOn (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} ∧ ∀ ξ, (U.v288850 ξ).Finite

def w712291 : Prop := U.w169128 ∧ IsConnected U.Ω

def v372544 (π : X' → X) (d : ℕ) : Prop := IsCoveringMapOn π U.Ω ∧ ∀ x ∈ U.Ω, (π ⁻¹' {x}).encard = d

def w166675 (O : Set (v506607 n)) (σ : v506607 n → X) : Prop :=
  IsOpen O ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ

def w750543 (f : X → ℂ) : Prop := ∀ O σ, U.w166675 O σ → DifferentiableOn ℂ (f ∘ σ) O

def w418478 (f : X → ℂ) : Prop := U.w750543 f ∧ ∃ (a : ℕ) (C : ℝ), ∀ x ∈ U.Ω,
  ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + w142498 (U.p x)) ^ (a * (U.Δ.totalDegree + 1))

def v124024 (w : X → ℝ≥0∞) : Set (X → ℂ) :=
  {f | U.w750543 f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ U.v296260 (fun x => ‖f x‖ₑ ^ 2 * w x) < ⊤}

def v179057 (φ : X → ℝ) : Set (X → ℂ) := U.v124024 fun x => ENNReal.ofReal (Real.exp (-φ x))

def v832321 (φ : X → ℝ) : Set (X → ℂ) :=
  {f | U.w750543 f ∧ (∀ x ∉ U.Ω, f x = 0) ∧ ∃ C : ℝ, ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (φ x)}

def w026923 (B : X → ℝ) : Prop := ∃ (r : ℕ) (W : Fin r → X → ℂ), (∀ i, U.w418478 (W i)) ∧
  ∀ x ∈ U.Ω, 0 < v728589 W x ∧ B x = Real.log (v728589 W x)

def v414791 (φ : X → ℝ) : Prop := ∃ B B', U.w026923 B ∧ U.w026923 B' ∧ φ = B - B'

def w021741 (φ : X → ℝ) : Prop := φ ∈ Submodule.span ℝ {B | U.w026923 B}

def w618655 (β : X → ℝ) : Prop := ∃ k : ℕ, 0 < k ∧ ∃ h ∈ U.v832321 ((k : ℝ) • β), h ≠ 0

def w907786 (φ : X → ℝ) : ℝ := ⨅ ε : Ioi (0 : ℝ),
  limsup (fun s : ℝ => (n.factorial * dim (U.v179057 (s • (φ + (ε : ℝ) • U.α))) : ℝ) / s ^ n) atTop

def w575226 (V : w166840 X n) (J : X → ℂ) : Prop := V.w169128 ∧ V.Ω.Nonempty ∧
  (∃ h, U.w418478 h ∧ V.Ω = {x ∈ U.Ω | h x ≠ 0} ∧ ∀ i, ∃ f, U.w418478 f ∧ ∀ x ∈ V.Ω, V.p x i * h x = f x) ∧
  (∀ f, U.w418478 f → V.w418478 f) ∧ V.w418478 J ∧ (∀ x ∈ V.Ω, J x ≠ 0) ∧
  ∀ O σ, U.w166675 O σ → ∀ ξ ∈ O, σ ξ ∈ V.Ω → (fderiv ℂ (V.p ∘ σ) ξ).det = J (σ ξ)

def w236986 (C : w166840 X 1) : ℤ := dim (C.v179057 C.α) - C.v957260

end w166840

def v094498 : (n : ℕ) → Filter (v506607 (n + 1) × v506607 (n + 1))
  | 0 => pure (0, 1)
  | n + 1 => (ae (volume : Measure (v506607 (n + 2)))).bind fun a => (v094498 n).map fun L =>
      (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)

structure w179078 (d : ℕ) : Type 1 where
  E : Type
  [top : TopologicalSpace E]
  q : E → v506607 d
  deg : ℕ
  deg_pos : 0 < deg
  covering : IsCoveringMapOn q {y | Function.Injective y}
  card : ∀ y, Function.Injective y → (q ⁻¹' {y}).encard = deg

attribute [instance] w179078.top

variable {X X' : Type} {n d : ℕ}

abbrev w179078.Over (E : w179078 d) (y : X → v506607 d) : Type := {z : X × E.E // y z.1 = E.q z.2}

def w179078.proj (E : w179078 d) (y : X → v506607 d) (z : E.Over y) : X := z.1.1

variable [TopologicalSpace X] [TopologicalSpace X']

def w166840.w919787 (U : w166840 X n) (y : X → v506607 (d + 2)) : Prop := Continuous y ∧
  (∀ x, Function.Injective (y x) ∧ y x 0 = 0 ∧ y x 1 = 1) ∧ ∀ i, U.w418478 fun x => y x i

def w738314 (y : X → v506607 d) (π : X' → X) : Prop := ∃ (E : w179078 d) (ι : X' → E.E), Continuous ι ∧
  (∀ z, E.q (ι z) = y (π z)) ∧ Function.Injective fun z => (π z, ι z)

def v034202 (y : X → v506607 d) (x : X) : ℝ := Real.log (w142498 (y x))

def v384309 (y : X → v506607 d) (x : X) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, (v034202 y x - Real.log (‖y x i - y x j‖ ^ 2))

end w439130.w705092
