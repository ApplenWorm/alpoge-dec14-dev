import P.M23568

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092
open w772194 (v506607 w142498)

def v190726 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (φ B : X → ℝ), U.w712291 →
  U.w021741 φ → U.w026923 B → 2 * dim (U.v179057 φ) ≤ dim (U.v179057 (φ + B)) + dim (U.v179057 (φ - B))

def w166840.v489398 {X : Type} {n : ℕ} (U : w166840 X (n + 1)) (a : v506607 (n + 1)) (x : X) : ℂ :=
  U.p x 0 - (a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ)

def v780435 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (a : v506607 (n + 1))
  (f : X → ℂ), U.w169128 → U.w750543 f → ((∀ x ∈ U.Ω, U.v489398 a x * f x = 0) → ∀ x ∈ U.Ω, f x = 0) ∧
  ((∀ x ∈ (U.slice a).Ω, f x = 0) → ∃ g, U.w750543 g ∧ ∀ x ∈ U.Ω, f x = U.v489398 a x * g x) ∧
  ((U.slice a).Δ ≠ 0 → (∀ u : ℕ, ∃ g, U.w750543 g ∧ ∀ x ∈ U.Ω, f x = U.v489398 a x ^ u * g x) → ∀ x ∈ U.Ω, f x = 0)

def w684909 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (B : X → ℝ), U.w169128 →
  U.w026923 B → ∀ᶠ L in v094498 n, ∀ m : ℕ, 1 ≤ m →
    (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.v179057 (B + (k : ℝ) • U.α)) : ℤ)) m =
      dim ((U.v532100 L).v179057 (B + (m : ℝ) • (U.v532100 L).α))

def w038216 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (φ : X → ℝ), U.w169128 →
  ContinuousOn φ U.Ω → U.v296260 (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ → ∀ᶠ L in v094498 n,
    (U.v532100 L).v296260 (fun x => ENNReal.ofReal (Real.exp (φ x + n * (U.v532100 L).α x))) < ⊤

def w870793 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : w166840 X 1) (B : X → ℝ) (m : ℕ), C.w169128 →
  C.w026923 B → 1 ≤ m → (dim (C.v179057 (B + (m : ℝ) • C.α)) : ℝ) = m * C.v957260 + C.v838020 B + C.w236986

def v126221 : Prop := ∀ (X : Type) [TopologicalSpace X] (C : w166840 X 1) (κ θ : X → ℝ) (ε : ℝ), C.w169128 →
  C.v414791 κ → C.v414791 θ → C.Le 0 θ → 0 ≤ ε →
  C.v296260 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤ → C.v838020 κ - (1 + ε) * C.v838020 θ ≤ 2 * C.w236986

def v692762 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n), U.w169128 → ∃ c : ℕ,
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.v832321 ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.v288850 (U.p x₀), x ≠ x₀ → f x = 0

structure w624524 : Prop where
  w409798 : v190726
  w112022 : v780435
  w474804 : w684909
  w437038 : w038216
  w263489 : w870793
  adjunction : v126221
  separation : v692762

end w439130.w705092
