import Mathlib

set_option autoImplicit false
noncomputable section
namespace w957154.K
open MeasureTheory Filter Topology Metric Set
open scoped ComplexOrder ContDiff NNReal ENNReal
open Function (Injective Bijective update)

section w395860
variable {κ : Type} [Fintype κ] [DecidableEq κ]
def v809484 (u : (κ → ℂ) → ℂ) (a : κ) (z : κ → ℂ) : ℂ :=
  (fderiv ℝ u z (Pi.single a 1) - Complex.I * fderiv ℝ u z (Pi.single a Complex.I)) / 2
def w499190 (u : (κ → ℂ) → ℝ) (z : κ → ℂ) : Matrix κ κ ℂ := fun a b => v809484 (fun y => star (v809484 (fun x => (u x : ℂ)) b y)) a z
def w392675 (H : κ → Matrix κ κ ℂ) : ℝ := (2 / Real.pi) ^ Fintype.card κ *
  (∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, H i (σ i) (τ i)).re
def v434556 (u : κ → (κ → ℂ) → ℝ) (z : κ → ℂ) : ℝ := w392675 fun i => w499190 (u i) z
def w236753 (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ContDiffOn ℝ ∞ u U ∧ ∀ z ∈ U, (w499190 u z).PosSemidef
def w119390 (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) (w : ℕ → (κ → ℂ) → ℝ) : Prop := (∀ l, w236753 U (w l)) ∧ TendstoLocallyUniformlyOn w u atTop U
def v156970 (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ∃ w, w119390 U u w
def w547448 (U : Set (κ → ℂ)) (h : (κ → ℂ) → ℝ) : Prop := w236753 U h ∧ w236753 U (-h)
def v359570 {X : Type} [TopologicalSpace X] (U : Set X) (χ : X → ℝ) : Prop := Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U
def w022940 {X : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (m : Measure X) : Prop :=
  m Uᶜ = 0 ∧ ∀ K ⊆ U, IsCompact K → m K < ⊤
def w152664 {X I : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (F : Filter I) (m : I → Measure X) (m' : Measure X) : Prop :=
  ∀ χ, v359570 U χ → Tendsto (fun i => ∫ z, χ z ∂m i) F (𝓝 (∫ z, χ z ∂m'))
def w933272 (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)) : Prop := w022940 U m ∧
  ∀ w : κ → ℕ → (κ → ℂ) → ℝ, (∀ i, w119390 U (u i) (w i)) → ∀ χ, v359570 U χ →
    Tendsto (fun l => ∫ z, χ z * v434556 (w · l) z) atTop (𝓝 (∫ z, χ z ∂m))
def w845128 (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Measure (κ → ℂ) := Classical.epsilon (w933272 U u)
def v364617 (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Prop := IsOpen U ∧ ∀ i, v156970 U (u i)
def v728589 {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2
def v642264 {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (v728589 z) / 2
def v208596 {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (1 + v728589 z) / 2
def w027524 {ι : Type} [Fintype ι] (D : Set (κ → ℂ)) (γ : (κ → ℂ) → ι → ℂ) (M : Set (ι → ℂ)) : Prop :=
  IsOpen D ∧ AnalyticOnNhd ℂ γ D ∧ MapsTo γ D M
def v857391 {ι : Type} [Fintype ι] (γ : (κ → ℂ) → ι → ℂ) (z : κ → ℂ) : ℕ := Module.finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap)
end w395860
def v783589 (P : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Prop) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ], P κ

def w076074 : Prop := v783589 fun κ _ _ => ∀ H : κ → Matrix κ κ ℂ, (∀ σ : Equiv.Perm κ, w392675 (H ∘ σ) = w392675 H) ∧ ((∀ i, (H i).PosSemidef) → 0 ≤ w392675 H) ∧
  (∀ A : Matrix κ κ ℂ, w392675 (fun i => A * H i * A.conjTranspose) = ‖A.det‖ ^ 2 * w392675 H) ∧
  (∀ i A (c : ℝ), w392675 (update H i (H i + (c : ℂ) • A)) = w392675 H + c * w392675 (update H i A)) ∧
  ∀ (s : Finset κ) (W : Submodule ℂ (κ → ℂ)), (∀ i, (H i).PosSemidef) → (∀ i ∈ s, ∀ v ∈ W, Matrix.vecMul v (H i) = 0) →
    (Fintype.card κ < Module.finrank ℂ W + s.card → w392675 H = 0) ∧ ((∀ i ∉ s, (H i).PosDef) → (∀ i ∈ s, ∀ v, Matrix.vecMul v (H i) = 0 → v ∈ W) →
      Module.finrank ℂ W + s.card ≤ Fintype.card κ → 0 < w392675 H)
def w111551 : Prop := v783589 fun κ _ _ => v783589 fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ u, IsOpen U → w027524 D γ U →
  (ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ (u ∘ γ) D ∧ ∀ z ∈ D, ∀ A : Matrix κ ι ℂ, (∀ a i, A a i = fderiv ℂ γ z (Pi.single a 1) i) →
    w499190 (u ∘ γ) z = A * w499190 u (γ z) * A.conjTranspose) ∧ (w236753 U u → w236753 D (u ∘ γ)) ∧ (v156970 U u → v156970 D (u ∘ γ))
def w218758 : Prop := v783589 fun κ _ _ => (∀ z : κ → ℂ, w499190 v728589 z = 1 ∧ (w499190 v208596 z).PosDef) ∧ w236753 {z : κ → ℂ | z ≠ 0} v642264 ∧ w236753 (univ : Set (κ → ℂ)) (v728589 - v208596) ∧
  (∀ z : κ → ℂ, z ≠ 0 → ∀ v, Matrix.vecMul v (w499190 v642264 z) = 0 ↔ v ∈ ℂ ∙ z) ∧ ∀ U : Set (κ → ℂ), IsOpen U →
  (∀ p : (κ → ℂ) → ℂ, AnalyticOnNhd ℂ p U → w547448 U (fun z => (p z).re) ∧ ((∀ z ∈ U, p z ≠ 0) → w547448 U fun z => Real.log ‖p z‖)) ∧
  ∀ u v, w236753 U u → w236753 U v → (∀ c ≥ (0 : ℝ), w236753 U (u + c • v)) ∧ ∀ ε > (0 : ℝ), w236753 U fun z => ε * Real.log (Real.exp (u z / ε) + Real.exp (v z / ε))
def w642110 : Prop := v783589 fun κ _ _ => ∀ (A : Type) [CommRing A] [Algebra ℂ A] (D : κ ⊕ κ → Derivation ℂ A A) (J : Ideal A) (φ : A →+ ℂ),
  (∀ c c' x, D c (D c' x) = D c' (D c x)) → (∀ c, ∀ x ∈ J, D c x ∈ J ∧ φ (D c x) = 0) →
    let w382937 := fun u : κ → A => ∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ j, D (.inl (σ j)) (D (.inr (τ j)) (u j))
    ∀ a ∈ J, ∀ u i, φ (a * w382937 u) = φ (u i * w382937 (update u i a))
def w001903 : Prop := v783589 fun κ _ _ => ∀ (U : Set (κ → ℂ)) a (u : κ → (κ → ℂ) → ℝ) i, IsOpen U → v359570 U a → ContDiff ℝ ∞ a →
  (∀ j, ContDiffOn ℝ ∞ (u j) U) → ∫ z, a z * v434556 u z = ∫ z, u i z * v434556 (update u i a) z
def w002434 : Prop := v783589 fun κ _ _ => ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧ K ⊆ interior K' ∧
  ∀ (u : κ → (κ → ℂ) → ℝ) (M : κ → ℝ), (∀ i, w236753 (interior K') (u i) ∧ ∀ z ∈ interior K', |u i z| ≤ M i) → ∫ z in K, v434556 u z ≤ C * ∏ i, M i
def v116446 : Prop := v783589 fun κ _ _ => ∀ (U : Set (κ → ℂ)) χ, IsOpen U → v359570 U χ → ContDiff ℝ ∞ χ → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧
  tsupport χ ⊆ interior K' ∧ ∀ (u u' : κ → (κ → ℂ) → ℝ) (M δ : ℝ), 0 ≤ M → 0 ≤ δ → (∀ i, w236753 (interior K') (u i) ∧ w236753 (interior K') (u' i) ∧
    ∀ z ∈ interior K', |u i z| ≤ M ∧ |u' i z| ≤ M ∧ (¬ (χ =ᶠ[𝓝 z] fun _ => χ z) → |u i z - u' i z| ≤ δ)) →
      |(∫ z, χ z * v434556 u z) - ∫ z, χ z * v434556 u' z| ≤ C * δ * (1 + M) ^ Fintype.card κ
def w199456 : Prop := v783589 fun κ _ _ => ∀ U : Set (κ → ℂ), IsOpen U → (∀ m m', w022940 U m → w022940 U m' →
    (∀ χ, v359570 U χ → ContDiff ℝ ∞ χ → 0 ≤ χ → ∫ z, χ z ∂m ≤ ∫ z, χ z ∂m') → m ≤ m') ∧
  ∀ m : ℕ → Measure (κ → ℂ), (∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ l in atTop, m l K ≤ C) →
    ((∀ χ, v359570 U χ → ContDiff ℝ ∞ χ → CauchySeq fun l => ∫ z, χ z ∂m l) → ∃ m', w022940 U m' ∧ w152664 U atTop m m') ∧
    ∀ m', w022940 U m' → w152664 U atTop m m' → (∀ O ⊆ U, IsOpen O → m' O ≤ liminf (m · O) atTop) ∧ ∀ K ⊆ U, IsCompact K → limsup (m · K) atTop ≤ m' K
def w961900 : Prop := v783589 fun κ _ _ => ∀ (U : Set (κ → ℂ)) u, v364617 U u → w933272 U u (w845128 U u) ∧ (∀ m, w933272 U u m → m = w845128 U u) ∧
  (∀ V u', IsOpen V → V ⊆ U → (∀ i, w547448 V (u' i - u i)) → v364617 V u' ∧ w845128 V u' = (w845128 U u).restrict V) ∧
  (∀ σ : Equiv.Perm κ, w845128 U (u ∘ σ) = w845128 U u) ∧ ((∀ i, w236753 U (u i)) → w845128 U u = (volume.restrict U).withDensity fun z => .ofReal (v434556 u z)) ∧
  ∀ i v (c c' : ℝ≥0), v156970 U v → w845128 U (update u i ((c : ℝ) • u i + (c' : ℝ) • v)) = c • w845128 U u + c' • w845128 U (update u i v)
def w176607 : Prop := v783589 fun κ _ _ => (∀ (U : ℕ → Set (κ → ℂ)) (u : ℕ → κ → (κ → ℂ) → ℝ) U' u', (∀ l, v364617 (U l) (u l)) → v364617 U' u' → (∀ K ⊆ U', IsCompact K → (∀ᶠ l in atTop, K ⊆ U l) ∧
    ∀ i, TendstoUniformlyOn (u · i) (u' i) atTop K) → w152664 U' atTop (fun l => w845128 (U l) (u l)) (w845128 U' u')) ∧
  ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ u (M : κ → ℝ), v364617 U u → (∀ i, ∀ z ∈ U, |u i z| ≤ M i) → (w845128 U u).real K ≤ C * ∏ i, M i
def w116636 : Prop := v783589 fun κ _ _ => v783589 fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ, IsOpen U → w027524 D γ U →
  (∀ (e : κ ≃ ι) u, v364617 U u → InjOn γ D → (∀ z ∈ D, Injective (fderiv ℂ γ z)) → ∀ A ⊆ D, MeasurableSet A → w845128 D (fun i => u (e i) ∘ γ) A = w845128 U u (γ '' A)) ∧
  ∀ (s : Finset κ) u, v364617 D u → (∀ z ∈ D, v857391 γ z < s.card) → (∀ i ∈ s, ∃ v, v156970 U v ∧ u i = v ∘ γ) → w845128 D u = 0
def w681911 : Prop := v783589 fun κ _ _ => ∀ (U : Set (κ → ℂ)) u (p : (κ → ℂ) → ℂ), v364617 U u → AnalyticOnNhd ℂ p U → (∀ z ∈ U, ∃ᶠ y in 𝓝 z, p y ≠ 0) →
  w845128 U u {z | p z = 0} = 0
def w805795 : Prop := v783589 fun κ _ _ => v783589 fun ι _ _ => ∀ (H : κ → Matrix κ κ ℂ) (G : ι → Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ), (∀ a, (H a).IsHermitian) →
  w392675 (Sum.elim (fun a => Matrix.fromBlocks (H a) 0 0 0) G) = w392675 H * w392675 fun i => (G i).toBlocks₂₂
def w252701 : Prop := v783589 fun κ _ _ => v783589 fun ι _ _ => ∀ (U : Set (κ → ℂ)) (D : Set (κ ⊕ ι → ℂ)) v (u : ι → (κ ⊕ ι → ℂ) → ℝ), v364617 U v → IsOpen D →
  MapsTo (· ∘ Sum.inl) D U → (∀ i, v156970 D (u i)) → ∀ g : (κ ⊕ ι → ℂ) → ℝ≥0∞, Measurable g →
    ∫⁻ z, g z ∂w845128 D (Sum.elim (fun a z => v a (z ∘ Sum.inl)) u) =
      ∫⁻ y, ∫⁻ x, g (Sum.elim y x) ∂w845128 {x | Sum.elim y x ∈ D} (fun i x => u i (Sum.elim y x)) ∂w845128 U v
def w018890 : Prop := v783589 fun κ _ _ => (∃ c > (0 : ℝ), ∀ z : κ → ℂ, v434556 (fun _ => v208596) z = c / (1 + v728589 z) ^ (Fintype.card κ + 1) ∧
    v434556 (fun i z => ‖z i‖ ^ 2) z = (2 / Real.pi) ^ Fintype.card κ) ∧
  IsProbabilityMeasure (w845128 (univ : Set (κ → ℂ)) fun _ => v208596) ∧ ∫⁻ z, .ofReal (∑ i, |Real.log ‖z i‖|) ∂w845128 (univ : Set (κ → ℂ)) (fun _ => v208596) ≠ ⊤
def w916260 : Prop := v783589 fun κ _ _ => v783589 fun ι _ _ => ∀ c : (ι → ℕ) → ℝ≥0, ∀ φ : κ → ι, ∃ c' : ℝ≥0, ∀ (U : Set (κ → ℂ)) (v : ι → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)),
  IsOpen U → (∀ j, v156970 U (v j)) → (∀ s : ι → ℕ, w845128 U (fun _ => ∑ j, ((s j + 1 : ℕ) : ℝ) • v j) = c s • m) → w845128 U (v ∘ φ) = c' • m

end w957154.K
