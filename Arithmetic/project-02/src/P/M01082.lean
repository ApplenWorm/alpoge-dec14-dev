import P.M62212

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace w439130.w705092.v651840
open w772194 (v506607 w142498 w292380 v809484 w117638 w984732 w553128 w737356)

structure w310941 (Y : Type) [MeasurableSpace Y] (n : ℕ) where
  p : Y → v506607 n
  sec : Y → v506607 n → Y
  base : Set (v506607 n)
  μ : Measure Y

def wt {Y : Type} (f : Y → ℂ) (φ : Y → ℝ) (x : Y) : ℝ≥0∞ := ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-φ x))

namespace w310941
variable {Y : Type} [MeasurableSpace Y] {n : ℕ} (C : w310941 Y n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def v202846 : Set Y := C.p ⁻¹' C.base

def v243971 (B : Set (v506607 n)) : w310941 Y n := ⟨C.p, C.sec, B, C.μ.restrict (C.p ⁻¹' B)⟩

def v374654 (f : Y → E) : Prop := ∀ x ∈ C.v202846, ContDiffAt ℝ ∞ (f ∘ C.sec x) (C.p x)

def w750543 (f : Y → ℂ) : Prop := ∀ x ∈ C.v202846, DifferentiableAt ℂ (f ∘ C.sec x) (C.p x)

def w499190 (φ : Y → ℝ) (x : Y) (v : v506607 n) : ℝ := w292380 (φ ∘ C.sec x) (C.p x) v

def w454723 (u : Y → ℂ) (x : Y) : v506607 n := w466165 (u ∘ C.sec x) (C.p x)

def w269440 (a : Y → v506607 n) (x : Y) : ℂ := w783253 (a ∘ C.sec x) (C.p x)

def w969028 (φ : Y → ℝ) : Prop := C.v374654 φ ∧ ∀ x ∈ C.v202846, ∀ v, 0 ≤ C.w499190 φ x v

def v307400 (v : Y → v506607 n) : Prop := ∀ x ∈ C.v202846, ∃ g : v506607 n → ℂ,
  ∀ᶠ ξ in 𝓝 (C.p x), ContDiffAt ℝ ∞ g ξ ∧ w466165 g ξ = v (C.sec x ξ)

def w869807 (u : Y → ℂ) (v : Y → v506607 n) : Prop := C.v374654 u ∧ ∀ x ∈ C.v202846, C.w454723 u x = v x

def w109665 (K : Set (v506607 n)) (f : Y → E) : Prop := IsCompact K ∧ K ⊆ C.base ∧ ∀ x ∈ C.v202846, C.p x ∉ K → f x = 0

def lift (O : Set (v506607 n)) (σ : v506607 n → Y) (θ : v506607 n → E) : Y → E := (σ '' O).indicator (θ ∘ C.p)

def α (x : Y) : ℝ := Real.log (1 + w142498 (C.p x))

def w632355 (C : w310941 Y (n + 1)) (a : v506607 (n + 1)) (g : Y → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ η, ∑' x : C.p ⁻¹' {v602423 a η}, g x

variable [TopologicalSpace Y]

def w166675 (O : Set (v506607 n)) (σ : v506607 n → Y) : Prop :=
  IsOpen O ∧ O ⊆ C.base ∧ ContinuousOn σ O ∧ ∀ ξ ∈ O, C.p (σ ξ) = ξ

def v149832 (O : Set (v506607 n)) {d : ℕ} (σ : Fin d → v506607 n → Y) : Prop :=
  (∀ i, C.w166675 O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (C.p ⁻¹' {ξ})

structure w767388 : Prop where
  t2 : T2Space Y
  second : SecondCountableTopology Y
  borel : BorelSpace Y
  isOpen : IsOpen C.base
  cont : Continuous C.p
  sec : ∀ x ∈ C.v202846, (∃ O, C.w166675 O (C.sec x) ∧ C.p x ∈ O) ∧ ∀ᶠ y in 𝓝 x, C.sec x (C.p y) = y
  split : ∀ O, IsOpen O → Convex ℝ O → O ⊆ C.base → ∃ (d : ℕ) (σ : Fin d → v506607 n → Y), C.v149832 O σ
  mass : ∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x

def v556251 (v : Y → v506607 n) : Prop := ∀ O σ, C.w166675 O σ → w957999 O (v ∘ σ) 0

def w609598 (a : Y → v506607 n) (b : Y → ℂ) : Prop := ∀ O σ, C.w166675 O σ → w376660 O (a ∘ σ) (b ∘ σ)

def w658539 (C : w310941 Y (n + 1)) (a : v506607 (n + 1)) (f : Y → ℂ) : Prop :=
  ∀ O σ, C.w166675 O σ → DifferentiableOn ℂ (fun η => f (σ (v602423 a η))) (v602423 a ⁻¹' O)

structure w265654 : Prop where
  restrict : ∀ B, IsOpen B → B ⊆ C.base → (C.v243971 B).w767388
  w752600 : ∀ x ∈ C.v202846, C.sec x (C.p x) = x
  w043687 : ∀ x ∈ C.v202846, ∀ᶠ ξ in 𝓝 (C.p x), C.sec x ξ ∈ C.v202846 ∧ C.p (C.sec x ξ) = ξ ∧ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] C.sec x
  w793227 : ∀ O σ, C.w166675 O σ → IsOpen (σ '' O) ∧ ∀ ξ ∈ O, C.sec (σ ξ) =ᶠ[𝓝 ξ] σ
  unique : ∀ O σ σ', C.w166675 O σ → C.w166675 O σ' → IsPreconnected O → (∃ ξ ∈ O, σ ξ = σ' ξ) → EqOn σ σ' O
  proper : ∀ K, IsCompact K → K ⊆ C.base → IsCompact (C.p ⁻¹' K)
  smooth : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Y → E), C.v374654 f →
    ContinuousOn f C.v202846 ∧ ∀ O σ, C.w166675 O σ → ContDiffOn ℝ ∞ (f ∘ σ) O
  pull : ∀ (E : Type) (f : v506607 n → E), ∀ x ∈ C.v202846, (fun y => f (C.p y)) ∘ C.sec x =ᶠ[𝓝 (C.p x)] f
  w499379 : ∀ f, C.w750543 f → C.v374654 f ∧ (∀ x ∈ C.v202846, AnalyticAt ℂ (f ∘ C.sec x) (C.p x)) ∧
    ∀ O σ, C.w166675 O σ → DifferentiableOn ℂ (f ∘ σ) O
  lift : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (v506607 n)) (σ : v506607 n → Y) (θ : v506607 n → E),
    C.w166675 O σ → ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ O →
      C.v374654 (C.lift O σ θ) ∧ C.w109665 (tsupport θ) (C.lift O σ θ) ∧ ∀ x ∈ C.v202846,
        (x ∈ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] θ) ∧ (x ∉ σ '' O → C.lift O σ θ ∘ C.sec x =ᶠ[𝓝 (C.p x)] 0)

structure w370008 : Prop where
  w709814 : ∀ᵐ x ∂C.μ, x ∈ C.v202846
  finite : ∀ K, IsCompact K → K ⊆ C.base → C.μ (C.p ⁻¹' K) < ⊤
  fibre : ∀ g : Y → ℝ≥0∞, ContinuousOn g C.v202846 → ∫⁻ x, g x ∂C.μ = ∫⁻ ξ in C.base, ∑' x : C.p ⁻¹' {ξ}, g x
  split : ∀ O d (σ : Fin d → v506607 n → Y), IsOpen O → C.v149832 O σ →
    C.μ.restrict (C.p ⁻¹' O) = ∑ i, C.μ.restrict (σ i '' O)
  w605475 : ∀ O σ, C.w166675 O σ → (∀ P : Y → Prop, (∀ᵐ x ∂C.μ.restrict (σ '' O), P x) ↔
    ∀ᵐ ξ ∂volume.restrict O, P (σ ξ)) ∧ ∀ g : Y → ℝ≥0∞, ∫⁻ x in σ '' O, g x ∂C.μ = ∫⁻ ξ in O, g (σ ξ)
  w793227 : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (O : Set (v506607 n)) (σ : v506607 n → Y) (g : Y → E),
    C.w166675 O σ → ∫ x in σ '' O, g x ∂C.μ = ∫ ξ in O, g (σ ξ) ∧
      ∀ q, MemLp g q (C.μ.restrict (σ '' O)) ↔ MemLp (g ∘ σ) q (volume.restrict O)
  cont : ∀ (E : Type) [NormedAddCommGroup E] (g : Y → E), ContinuousOn g C.v202846 → AEStronglyMeasurable g C.μ ∧
    (∀ K q, C.w109665 K g → MemLp g q C.μ) ∧ ∀ W, IsOpen W → IsCompact (closure W) → closure W ⊆ C.base →
      (∃ b, ∀ x ∈ C.p ⁻¹' W, ‖g x‖ ≤ b) ∧ ∀ q, MemLp g q (C.v243971 W).μ

structure w738162 : Prop where
  exact : ∀ v, C.v307400 v → C.v374654 v ∧ C.v556251 v
  w454723 : ∀ u, C.v374654 u → C.v307400 (C.w454723 u) ∧ ∀ K, C.w109665 K u → C.w109665 K (C.w454723 u)
  w269440 : ∀ a, C.v374654 a → C.v374654 (C.w269440 a) ∧ C.w609598 a (C.w269440 a) ∧ ∀ K, C.w109665 K a → C.w109665 K (C.w269440 a)
  linear : ∀ (a a' : Y → v506607 n) (c : ℂ), C.v374654 a → C.v374654 a' → C.v374654 (a + a') ∧ C.v374654 (c • a) ∧
    ∀ x ∈ C.v202846, C.w269440 (a + a') x = C.w269440 a x + C.w269440 a' x ∧ C.w269440 (c • a) x = c * C.w269440 a x
  w499190 : ∀ (φ : Y → ℝ) (κ : v506607 n → ℝ), C.v374654 φ → ContDiffOn ℝ ∞ κ C.base → C.v374654 (fun x => φ x + κ (C.p x)) ∧
    ∀ x ∈ C.v202846, ∀ v, C.w499190 (fun x => φ x + κ (C.p x)) x v = C.w499190 φ x v + w292380 κ (C.p x) v

end w310941

def v783589 (P : ∀ {Y : Type} [MeasurableSpace Y] {n : ℕ}, w310941 Y n → [TopologicalSpace Y] → Prop) : Prop :=
  ∀ (n : ℕ) (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] (C : w310941 Y n), C.w767388 → P C

def w922884 : Prop := v783589 w310941.w265654

def w329878 : Prop := v783589 w310941.w370008

def w527779 : Prop := v783589 w310941.w738162

end w439130.w705092.v651840
