import P.M00017
import P.M49245

noncomputable section

open Metric Set Filter Topology
open scoped LaurentSeries

namespace w439130.w705092.w541206

variable {X : Type} {n g : ℕ}

def w569116.v374654 {R : Type} [CommRing R] (C : w569116 R g) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  Function.Injective ρ → IsIntegrallyClosed (C.map ρ).ring

def w887255 (C : ℂ → w569116 ℂ g) (N : ℕ) (e : ℤ) (C' : ℂ → w569116 ℂ g) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C' s).c j w) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (C' s).w658876 = (C' 0).w658876 ∧ (C' s).v225906) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((C (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (C (s ^ N)).v463352 (C' s) (s ^ e) (Φ s)

def w013670 [TopologicalSpace X] (U : w166840 X n) (C : X → w569116 ℂ g) (ψ θ : X → ℝ) : Prop := ∀ σ, U.w650034 σ →
  (∃ N e C', w887255 (C ∘ σ) N e C' ∧ ¬ (C' 0).w839332 ∧ w253765 σ ψ (-e / N) ∧
    (e = 0 → IsIntegrallyClosed (C' 0).ring → w253765 σ θ 0)) ∧
  (w253765 σ θ 0 → ∃ N C', w887255 (C ∘ σ) N 0 C' ∧ IsIntegrallyClosed (C' 0).ring)

def w752969 : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : w569116 R g),
  0 < g → C.v225906 → C.v374654 → ∃ h ≠ (0 : R), ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n)
    (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) → (∀ x, ρ x h ≠ 0) → IsPreconnected U.Ω →
    w013670 U (fun x => C.map (ρ x)) ψ θ → ∃ A : v298554 X, A.v225917 U ψ ∧ A.w768802 U θ

end w439130.w705092.w541206
