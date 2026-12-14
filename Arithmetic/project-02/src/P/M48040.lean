import P.M49245
import P.M40020
import P.M50856

noncomputable section

open Set Filter Topology Metric

namespace w439130.w705092.w057328
open w772194 (v506607 w142498)
open Order v746865

def w218170 {X Z : Type} [TopologicalSpace Z] (G : Type) [Group G] [MulAction G Z] (π : Z → X) (σ : ℂ → X)
    (P : G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
  (∀ θ ∈ Icc 0 (2 * Real.pi), π (γ θ) = σ (circleMap 0 r θ)) → ∀ g : G, γ (2 * Real.pi) = g • γ 0 → P g

def w492574 {G T : Type} [Group G] [MulAction G T] (c : T → T → ℝ) (m : ℝ) (g : G) : Prop :=
  ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, c t (g ^ l • b) = c t b + l * m

def w044254 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : w166840 X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (x : ℝ → X) (η : ℝ → ℂ) (l m : ℝ), C.w169128 → v431334 G π C.Ω → w129442 G C π c w μ a u → 0 < l →
  Continuous x → ContDiff ℝ 1 η → (∀ θ, x θ ∈ C.Ω ∧ C.p (x θ) 0 = η θ) → Function.Periodic x l →
  (∀ γ : ℝ → Z, ContinuousOn γ (Icc 0 l) → (∀ θ ∈ Icc 0 l, π (γ θ) = x θ) → ∀ g : G, γ l = g • γ 0 → w492574 c m g) →
    |(∫ θ in (0 : ℝ)..l, a (x θ) (deriv η θ)) - m| ≤ ∫ θ in (0 : ℝ)..l, √(μ (x θ)) * ‖deriv η θ‖

def w491143 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] (C : w166840 X 1) (π : Z → X) (c : T → T → ℝ) (w μ : X → ℝ) (a : X → ℂ →L[ℝ] ℝ) (u : Z → T → ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ) (b : Option ℂ),
  C.w169128 → v431334 G π C.Ω → w129442 G C π c w μ a u → C.w038698 β e σ r₀ →
  (∀ i, w218170 G π (σ i) (w492574 c (m i))) → (∀ c, b = some c → c ∈ v852754 C) → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    |w149455 (fun t => ⇑(∑ᶠ x ∈ C.v288850 (v749107 t), a x)) b r - ∑ i with β i = b, m i| ≤
      C.v957260 * w149455 (fun t v => √(w183201 (fun t => ∑ᶠ x ∈ C.v288850 (v749107 t), w x) t) * ‖v‖) b r

def w731908 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : w166840 X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (L : X → ℝ) (δ : ℝ)
  (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (r₀ : ℝ) (m : Fin k → ℝ), w736986 G C π c s L →
  C.w580764 L δ → C.w038698 β e σ r₀ → (∀ i, w218170 G π (σ i) (w492574 c (m i))) → |∑ i, m i| ≤ 2 * δ

def w011231 : Prop := ∀ (X Z G T : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T] [Nonempty T] (C : w166840 X 1) (π : Z → X) (c : T → T → ℝ) (s : Z → ℂ) (ψ L : X → ℝ), C.w169128 →
  v431334 G π C.Ω → w604492 c → (∀ (g : G) s t, c (g • s) (g • t) = c s t) → C.w021741 ψ → C.w021741 L →
  w934487 C π s L → (∃ t ∉ v852754 C, w233207 C π s (v749107 t)) →
  (∀ σ a, C.w650034 σ → w253765 σ ψ a → w218170 G π σ (w492574 c (-a))) → C.v838020 ψ ≤ 2 * C.v838020 L

def w813886 : Prop := ∀ (X : Type) [TopologicalSpace X] (A : v298554 X) (i k : ℕ) (V : w166840 (A.v752461 i) k)
  (L : A.v752461 i → ℝ) (c : ℝ), V.w712291 → V.v414791 L → 0 < c →
  (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.v791119 h)).v832321 (L ∘ A.v791119 h))) →
    ∃ f : A.Z → ℂ, w934487 V Quotient.mk'' f L ∧ ∃ z, Quotient.mk'' z ∈ V.Ω ∧ f z ≠ 0

def w300493 : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (σ : ℂ → X) (r : ℝ), v431334 G π univ → ContinuousOn σ (ball 0 r \ {0}) →
  w218170 G π σ (· = 1) → ∃ τ : ℂ → Z, ContinuousOn τ (ball 0 r \ {0}) ∧ ∀ s, π (τ s) = σ s

def w963007 : Prop := ∀ (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : ℂ → X) (O W : Set ℂ), v431334 G π univ → IsOpen O → Convex ℝ O → W ⊆ O →
  (∀ h ∈ O, ∀ᶠ w in 𝓝[≠] h, w ∈ W) → ContinuousOn x W → (∀ h ∈ O \ W, w218170 G π (fun s => x (h + s)) (· = 1)) →
    IsPreconnected W ∧ ∀ w z, π z = x w → ∃ τ : ℂ → Z, ContinuousOn τ W ∧ τ w = z ∧ ∀ s, π (τ s) = x s

def w009535 : Prop := ∀ (P X Z : Type) [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Z]
  (π : Z → X) (W : Set (P × ℂ)) (τ : P × ℂ → Z), IsCoveringMap π → IsOpen W → ContinuousOn (π ∘ τ) W →
  (∀ p, (p, 0) ∈ W ∧ (p, 1) ∈ W ∧ IsPreconnected {l | (p, l) ∈ W} ∧ ContinuousOn (fun l => τ (p, l)) {l | (p, l) ∈ W}) →
  Continuous (fun p => τ (p, 0)) → Continuous fun p => τ (p, 1)

def w442268 : Prop := ∀ (n : ℕ) (X Z G : Type) [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  (π : Z → X) (x : v506607 n → X) (O : Set (v506607 n)) (h : v506607 n → ℂ), v431334 G π univ → IsOpen O → Convex ℝ O →
  DifferentiableOn ℂ h O → ContinuousOn x {ζ ∈ O | h ζ ≠ 0} → (∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
    w218170 G π (fun s => x (ζ + s • v)) (· = 1)) → IsPreconnected {ζ ∈ O | h ζ ≠ 0} ∧
    ∀ ζ z, π z = x ζ → ∃ τ : v506607 n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ ζ = z ∧ ∀ ξ, π (τ ξ) = x ξ

def w889499 {X : Type} {n : ℕ} (T : v930162 X n) (ζ : ℂ → v506607 n) : Prop :=
  AnalyticAt ℂ ζ 0 ∧ ζ 0 ∈ ball T.c (2 * T.r) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s ∈ T.v202846

def w930367 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (T : v930162 X n) (θ : X → ℝ)
  (a : Fin n → ℕ) (ζ : ℂ → v506607 n), U.w712291 → T.w892331 U → T.v472058 θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → w889499 T ζ →
    U.w650034 (T.ι ∘ ζ) ∧ w253765 (T.ι ∘ ζ) θ (-∑ i, a i * analyticOrderNatAt (fun s => ζ s i) 0)

def w635829 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (T : Fin N → v930162 X n),
  U.w712291 → v665085 U T → ∃ h, U.w418478 h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ σ, U.w650034 σ →
    (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (σ s) ≠ 0) →
      ∃ γ ζ, w889499 (T γ) ζ ∧ ζ 0 ∈ closedBall (T γ).c (T γ).r ∧ σ =ᶠ[𝓝[≠] 0] (T γ).ι ∘ ζ

def w876017 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (A : v298554 X) (T : v930162 X n)
  (θ : X → ℝ) (a : Fin n → ℕ), U.w712291 → T.w892331 U → T.v472058 θ (fun ζ => (∏ i, ζ i ^ a i)⁻¹) → A.w768802 U θ →
  ∀ w183258 ∈ ball T.c (2 * T.r), ∃ ρ > (0 : ℝ), ∃ m : (Fin n → ℕ) → A.G, ∀ ζ, w889499 T ζ → ζ 0 ∈ ball w183258 ρ →
    A.v858877 (T.ι ∘ ζ) (IsConj (m fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0))

def w155422 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (A : v298554 X)
  (T : Fin N → v930162 X n) (θ : X → ℝ) (a : Fin N → Fin n → ℕ), U.w712291 → v665085 U T →
  (∀ γ, (T γ).v472058 θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) → A.w768802 U θ → A.w060531 U θ

def w170343 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (A : v298554 X)
  (T : Fin N → v930162 X n) (θ κ Λ : X → ℝ) (a : Fin N → Fin n → ℕ), U.w712291 → v665085 U T → ContinuousOn κ U.Ω →
  ContinuousOn Λ U.Ω → (∀ γ, ((T γ).v472058 θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).v137734 Λ ∧
    (T γ).v472058 κ fun ζ => (T γ).J ((T γ).ι ζ) / v516291 (a γ) ζ) → A.w768802 U θ → A.w723051 U κ Λ

end w439130.w705092.w057328
