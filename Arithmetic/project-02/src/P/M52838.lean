import P.M12990

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure w449565 (φ f : B) (b : Fin k → B) (u : w209440 k d) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop where
  pos : 0 < k
  basis : v359387 φ b
  finite : ∀ T, (w715738 φ T).Finite
  cofinite : ∀ᶠ T in cofinite, (u.F T).Separable
  monic : ∀ T, (u.F T).Monic
  natDegree : ∀ T, (u.F T).natDegree = k
  bijOn : ∀ T, (u.F T).Separable → BijOn (fun w => w f) (w715738 φ T) ((u.F T).rootSet ℂ)
  point : ∀ z ∈ u.w482450 univ, x z φ = z.1 ∧ x z f = z.2

def w161478 (u : w209440 k d) (Δ : MvPolynomial (Fin 1) ℂ) : Prop :=
  ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 ↔ (u.F (ξ 0)).Separable

def v024771 (u : w209440 k d) (Δ : MvPolynomial (Fin 1) ℂ) (h : ℂ × ℂ → ℂ) : Prop :=
  (w349048 u Δ).w418478 h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.w482450 (ball β r), ‖h z‖ ≤ M

end w439130.w705092.w742786
