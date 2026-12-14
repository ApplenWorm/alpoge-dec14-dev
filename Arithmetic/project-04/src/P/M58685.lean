import P.M40759

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092
open w772194 (v506607 w142498)

def w742713 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n), U.w169128 →
  ContinuousOn U.p U.Ω ∧ (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.v288850 ξ).ncard = U.v957260) ∧
  (∀ O : Set (v506607 n), IsOpen O → Convex ℝ O → (∀ ξ ∈ O, MvPolynomial.eval ξ U.Δ ≠ 0) →
    ∃ σ : Fin U.v957260 → v506607 n → X, (∀ i, U.w166675 O (σ i)) ∧ ∀ ξ ∈ O, BijOn (fun i => σ i ξ) univ (U.v288850 ξ)) ∧
  (∀ O σ, U.w166675 O σ → ∀ ξ ∈ O, ∀ᶠ x in 𝓝[U.Ω] (σ ξ), σ (U.p x) = x) ∧
  (∀ f : X → ℂ, U.w750543 f ↔ ∀ x ∈ U.Ω, ∃ O σ, U.w166675 O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x ∧
    DifferentiableOn ℂ (f ∘ σ) O) ∧
  (∀ f, U.w750543 f → ContinuousOn f U.Ω) ∧
  (IsPreconnected U.Ω → ∀ f, U.w750543 f → (∃ x ∈ U.Ω, f x ≠ 0) → U.Ω ⊆ closure {x ∈ U.Ω | f x ≠ 0} ∧
    volume (U.p '' {x ∈ U.Ω | f x = 0}) = 0) ∧
  ∀ x ∈ U.Ω, w166840.w712291 ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩

def w145061 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n), U.w169128 →
  (T2Space U.Ω ∧ SecondCountableTopology U.Ω ∧ LocallyCompactSpace U.Ω ∧
    ∀ [MeasurableSpace U.Ω] [BorelSpace U.Ω], ∃ μ : Measure U.Ω, IsLocallyFiniteMeasure μ ∧ μ.IsOpenPosMeasure ∧
      ∀ g : X → ℝ≥0∞, Measurable (U.Ω.domRestrict g) →
        (Measurable fun ξ => ∑' x : U.v288850 ξ, g x) ∧ U.v296260 g = ∫⁻ x, g x.1 ∂μ) ∧
  (∀ w : X → ℝ≥0∞, ContinuousOn w U.Ω → (Submodule.span ℂ (U.v124024 w) : Set (X → ℂ)) = U.v124024 w) ∧
  (∀ φ : X → ℝ, (Submodule.span ℂ (U.v832321 φ) : Set (X → ℂ)) = U.v832321 φ) ∧
  U.v296260 (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤

def w875126 : Prop := ∀ (n : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] (U : w166840 X n)
  (π : X' → X) (d : ℕ), U.w169128 → U.v372544 π d → (U.pull π).w169128 ∧ (U.pull π).v957260 = d * U.v957260 ∧
  (∀ f, U.w750543 f → (U.pull π).w750543 (f ∘ π)) ∧ (∀ f, U.w418478 f → (U.pull π).w418478 (f ∘ π)) ∧
  (∀ B, U.w026923 B → (U.pull π).w026923 (B ∘ π)) ∧ (∀ φ, U.w021741 φ → (U.pull π).w021741 (φ ∘ π)) ∧
  (∀ f, (U.pull π).w750543 f → U.w750543 fun x => ∑ᶠ z ∈ π ⁻¹' {x}, f z) ∧
  (∀ g : X' → ℝ≥0∞, (U.pull π).v296260 g = U.v296260 fun x => ∑' z : π ⁻¹' {x}, g z) ∧
  (∀ V J, 0 < d → U.w575226 V J → (∀ f, (U.pull π).w418478 f → (V.pull π).w418478 f) →
    (U.pull π).w575226 (V.pull π) (J ∘ π)) ∧
  ∀ (X'' : Type) [TopologicalSpace X''] (ϖ : X'' → X') (e : ℕ), (U.pull π).v372544 ϖ e → U.v372544 (π ∘ ϖ) (e * d)

def w962545 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)), U.w169128 →
  (∀ᵐ a : v506607 (n + 1), (U.slice a).Δ ≠ 0) ∧ ∀ a, (U.slice a).Δ ≠ 0 → (U.slice a).w169128 ∧ (U.slice a).v957260 = U.v957260 ∧
    (∀ f, U.w750543 f → (U.slice a).w750543 f) ∧ (∀ f, U.w418478 f → (U.slice a).w418478 f) ∧
    (∀ B, U.w026923 B → (U.slice a).w026923 B) ∧ (U.slice a).Le U.α (U.slice a).α ∧ (U.slice a).Le (U.slice a).α U.α

def w726479 : Prop := ∀ n : ℕ, (v094498 n).NeBot ∧ (∀ᶠ L in v094498 n, L.1 (Fin.last n) = 0 ∧ L.2 (Fin.last n) = 1) ∧
  (∀ O : Set (v506607 (n + 1)), IsOpen O → O.Nonempty → ∃ᶠ L in v094498 n, ∃ s : ℂ, L.1 + s • L.2 ∈ O) ∧
  (∀ (X : Type) (C : w166840 X 1), C.v532100 (0, 1) = C) ∧
  (∀ (X : Type) (U : w166840 X (n + 2)) (a : v506607 (n + 2)) (L : v506607 (n + 1) × v506607 (n + 1)), (U.slice a).v532100 L =
    U.v532100 (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2)) ∧
  ∀ (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)), U.w169128 → ∀ᶠ L in v094498 n,
    (U.v532100 L).w169128 ∧ (U.v532100 L).v957260 = U.v957260 ∧ (∀ f, U.w750543 f → (U.v532100 L).w750543 f) ∧
    (∀ f, U.w418478 f → (U.v532100 L).w418478 f) ∧ (∀ B, U.w026923 B → (U.v532100 L).w026923 B) ∧
    (∀ φ, U.w021741 φ → (U.v532100 L).w021741 φ) ∧ (U.v532100 L).Le U.α (U.v532100 L).α ∧ (U.v532100 L).Le (U.v532100 L).α U.α

def w879523 : Prop := ∀ (n : ℕ) (O : Set (v506607 n)) (h f : v506607 n → ℂ), IsOpen O → DifferentiableOn ℂ h O →
  O ⊆ closure {ξ ∈ O | h ξ ≠ 0} → DifferentiableOn ℂ f {ξ ∈ O | h ξ ≠ 0} →
  (∀ ξ ∈ O, ∃ r > 0, ∫⁻ z in ball ξ r ∩ {ξ ∈ O | h ξ ≠ 0}, ‖f z‖ₑ ^ 2 < ⊤) →
    ∃ g, DifferentiableOn ℂ g O ∧ EqOn g f {ξ ∈ O | h ξ ≠ 0}

def w110100 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n), U.w169128 →
  (∀ Q : MvPolynomial (Fin n) ℂ, U.w418478 fun x => MvPolynomial.eval (U.p x) Q) ∧
  (∀ f g, U.w418478 f → U.w418478 g → U.w418478 (f + g) ∧ U.w418478 (f * g)) ∧
  (∀ f g, U.w418478 f → EqOn f g U.Ω → U.w418478 g) ∧
  (∀ f, U.w418478 f → ∃ (a : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
    ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = ∏ᶠ x ∈ U.v288850 ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)) ∧
  (∀ f, U.w418478 f → (∀ x ∈ U.Ω, f x ≠ 0) → U.w418478 f⁻¹) ∧
  U.w026923 0 ∧ U.w026923 U.α ∧ (∀ B B', U.w026923 B → U.w026923 B' → U.w026923 (B + B')) ∧
  ∀ φ, U.w021741 φ → ContinuousOn φ U.Ω ∧
    ∃ a : ℕ, U.Le φ fun x => a * ((U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖)

def v693902 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (ι : Type) [Fintype ι]
  (f : ι → X → ℂ) (m : ℕ) (w545084 : v506607 n) (r b : ℝ), U.w169128 → (∀ i, f i ∈ U.v832321 ((m : ℝ) • U.α)) → 0 < r →
  (∀ ξ ∈ closedBall w545084 r, MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∑ᶠ x ∈ U.v288850 ξ, v728589 f x ≤ b) →
    ∀ ξ, ∑ᶠ x ∈ U.v288850 ξ, v728589 f x ≤ b * max 1 (‖ξ - w545084‖ / r) ^ (2 * m)

def v688080 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (ι : Type) [Finite ι]
  (B : ι → X → ℝ), U.w169128 → (∀ i, U.w021741 (B i)) → ∃ E c : ℕ, ∀ φ ∈ Submodule.span ℝ (range B), ∀ f ∈ U.v179057 φ,
    (fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * f x) ∈ U.v832321 (φ + (c : ℝ) • U.α)

def w234647 : Prop := ∀ (n μ : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (A : Submodule ℂ (X → ℂ))
  (ξ : v506607 n), U.w169128 → MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ f ∈ A, U.w750543 f) →
    ∃ l : A →ₗ[ℂ] (Fin (U.v957260 * (μ + n - 1).choose n) → ℂ), ∀ f, l f = 0 → ∃ C : ℝ, ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.v288850 ζ,
      ‖f.1 x‖ ≤ C * ‖ζ - ξ‖ ^ μ

def w722552 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n), U.w169128 →
  (∀ m : ℕ, dim (U.v832321 ((m : ℝ) • U.α)) ≤ U.v957260 * (m + n).choose n) ∧ ∀ φ, U.w021741 φ →
    Module.Finite ℂ (Submodule.span ℂ (U.v179057 φ)) ∧ Module.Finite ℂ (Submodule.span ℂ (U.v832321 φ)) ∧
    (∀ f ∈ U.v179057 φ ∪ U.v832321 φ, U.w418478 f) ∧ U.v832321 φ ⊆ U.v179057 (φ + (n + 1 : ℝ) • U.α) ∧
    ∃ C : ℝ, ∀ s ≥ (1 : ℝ), (dim (U.v179057 (s • φ)) : ℝ) ≤ C * s ^ n

def w857110 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U V : w166840 X n) (J : X → ℂ), U.w712291 →
  U.w575226 V J → V.w712291 ∧ (∀ B, U.w026923 B → V.w026923 B) ∧ (∀ φ, U.w021741 φ → V.w021741 φ) ∧
  ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), U.v372544 π d → V.v372544 π d ∧
    (∀ f, (U.pull π).w750543 f → (V.pull π).w750543 f) ∧ (∀ f, (U.pull π).w418478 f → (V.pull π).w418478 f) ∧
    (∀ g : X' → ℝ≥0∞, ContinuousOn g (π ⁻¹' V.Ω) → (V.pull π).v296260 g = (U.pull π).v296260 fun z => ‖J (π z)‖ₑ ^ 2 * g z) ∧
    ∀ φ : X' → ℝ, ContinuousOn φ (π ⁻¹' U.Ω) →
      (∀ f ∈ (V.pull π).v179057 φ, ∃ g ∈ (U.pull π).v179057 φ, ∀ z ∈ π ⁻¹' V.Ω, g z = f z * J (π z)) ∧
      (∀ f ∈ (V.pull π).v832321 φ, ∃ g ∈ (U.pull π).v832321 φ, EqOn g f (π ⁻¹' V.Ω)) ∧
      dim ((V.pull π).v179057 φ) = dim ((U.pull π).v179057 φ) ∧ dim ((V.pull π).v832321 φ) = dim ((U.pull π).v832321 φ)

def w166840.Indep {X ι : Type} {n : ℕ} (U : w166840 X n) (f : ι → X → ℂ) (h : X → ℂ) : Prop :=
  ∀ Q : MvPolynomial ι ℂ, Q ≠ 0 → ∃ x ∈ U.Ω, h x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) Q ≠ 0

def w923303 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (g : X → ℂ), U.w712291 →
  U.w418478 g → (∃ x ∈ U.Ω, g x ≠ 0) → (∃ V, U.w575226 V 1 ∧ V.p = U.p ∧ ∀ x ∈ V.Ω, g x ≠ 0) ∧
  ∀ (f : Fin n → X → ℂ) (h : X → ℂ), (∀ i, U.w418478 (f i)) → U.w418478 h → U.Indep f h →
    ∃ V J, U.w575226 V J ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 ∧ ∀ i, V.p x i = f i x / h x

def w845019 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (ι : Type) [Fintype ι]
  (W : ι → X → ℂ) (a : ι) (b : Fin n → ι), U.w712291 → (∀ i, U.w418478 (W i)) → U.Indep (W ∘ b) (W a) →
    ∃ (V : w166840 X n) (J h : X → ℂ) (C : ℝ), U.w575226 V J ∧ U.w418478 h ∧ ∀ x ∈ V.Ω, h x ≠ 0 ∧
      v728589 W x ≤ C * (‖h x‖ ^ 2 * (1 + w142498 (V.p x))) ∧ ‖h x‖ ^ 2 * (1 + w142498 (V.p x)) ≤ C * v728589 W x

def w946858 (β : Option ℂ) (e : ℕ) (s : ℂ) : ℂ := β.elim (s ^ e)⁻¹ fun b => b + s ^ e

def w940834 (e : ℕ) (r : ℝ) : Set ℂ := {s | s ≠ 0 ∧ ‖s‖ ^ e < r}

def w166840.w038698 {X ι : Type} [TopologicalSpace X] (C : w166840 X 1) (β : ι → Option ℂ) (e : ι → ℕ) (σ : ι → ℂ → X)
    (r : ℝ) : Prop := 0 < r ∧
  (∀ b : ℂ, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ‖b‖ + r < r⁻¹ ∧
    ∀ b' : ℂ, MvPolynomial.eval (fun _ => b') C.Δ = 0 → b' ≠ b → 2 * r < ‖b' - b‖) ∧
  (∀ i, 0 < e i ∧ (∀ b, β i = some b → MvPolynomial.eval (fun _ => b) C.Δ = 0) ∧ ContinuousOn (σ i) (w940834 (e i) r) ∧
    ∀ s ∈ w940834 (e i) r, σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = w946858 (β i) (e i) s) ∧
  ∀ x ∈ C.Ω, (r⁻¹ < ‖C.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r) →
    ∃! z : ι × ℂ, z.2 ∈ w940834 (e z.1) r ∧ σ z.1 z.2 = x

def w253765 {X : Type} (σ : ℂ → X) (φ : X → ℝ) (a : ℝ) : Prop :=
  ∃ c, ∀ᶠ s in 𝓝[≠] (0 : ℂ), |φ (σ s) - a * Real.log (‖s‖ ^ 2)| ≤ c

def w934778 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : w166840 X 1), C.w169128 →
  ∃ (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r : ℝ), C.w038698 β e σ r

def w216090 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : w166840 X 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → X) (r : ℝ), C.w169128 → C.w038698 β e σ r →
  (∀ f i, C.w750543 f → DifferentiableOn ℂ (f ∘ σ i) (w940834 (e i) r)) ∧
  (∀ f, C.w750543 f → (C.w418478 f ↔ ∀ i, MeromorphicAt (f ∘ σ i) 0)) ∧
  (∀ φ i, C.v414791 φ → ∃ a : ℤ, w253765 (σ i) φ a) ∧ (∀ φ i, C.w021741 φ → ∃ a, w253765 (σ i) φ a) ∧
  (∀ (φ : X → ℝ) (a : Fin k → ℝ), ContinuousOn φ C.Ω → (∀ i, w253765 (σ i) φ (a i)) → C.w580764 φ (-∑ i, a i)) ∧
  (∀ b : Option ℂ, (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) → ∑ i with β i = b, e i = C.v957260) ∧
  ∀ g : X → ℝ≥0, ContinuousOn g C.Ω → (C.v296260 (fun x => g x) < ⊤ ↔ ∀ i,
    ∫⁻ s in w940834 (e i) (r / 2), g (σ i s) * ‖deriv (w946858 (β i) (e i)) s‖ₑ ^ 2 < ⊤)

def w359346 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : w166840 X 1), C.w169128 →
  (∀ φ δ, C.w580764 φ δ → C.v838020 φ = δ) ∧ C.v838020 C.α = C.v957260 ∧
  (∀ f, C.w418478 f → (∀ x ∈ C.Ω, f x ≠ 0) → C.v838020 (fun x => Real.log (‖f x‖ ^ 2)) = 0) ∧
  (∀ B, C.w026923 B → 0 ≤ C.v838020 B) ∧ ∀ φ, C.w021741 φ → C.w580764 φ (C.v838020 φ) ∧
    (∀ c : ℝ, C.v838020 (c • φ) = c * C.v838020 φ) ∧
    (∀ ψ, C.w021741 ψ → C.v838020 (φ + ψ) = C.v838020 φ + C.v838020 ψ ∧ (C.Le φ ψ → C.v838020 φ ≤ C.v838020 ψ)) ∧
    ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (d : ℕ), C.v372544 π d →
      (C.pull π).v838020 (φ ∘ π) = d * C.v838020 φ

end w439130.w705092
