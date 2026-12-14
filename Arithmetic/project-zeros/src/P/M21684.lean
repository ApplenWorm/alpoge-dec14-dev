module
public import P.M21837

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w920300.w209100
open w357961 w357961.w904492 w357961.w080701 w903466

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)}

theorem w190435 (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ w555703 f g) {ξ : w250134 p M}
    (hξ : ξ.w106031) :
    ∃ η : w250134 p M, η.w106031 ∧ (∀ s, η.v892529 s = ξ.v892529 (v482624 f g s)) ∧ η.v201174 ≤ w555703 f g * ξ.v201174 ∧
      (∀ (s : OnePoint (w702044 p)) (z : M.F),
        (w644355 f g s : ℝ) * w628217.v748064 (v482624 f g s) z ξ ≤ w628217.v748064 s ((w644355 f g s : ℝ≥0) • z) η) ∧
      (∀ u : M.F, w530770 (w628217.w220534 _ u) η = w530770 (w628217.w220534 _ u) ξ) ∧ w225675 η = w225675 ξ :=
  ⟨w591411 f g hfg hδ ξ, w040199 f g hfg hδ hξ, w382207 f g hfg hδ ξ, w849521 f g hfg hδ hξ,
    w092496 f g hfg hδ hξ, w698879 f g hfg hδ ξ, w127160 f g hfg hδ ξ⟩

end w920300.w209100
