module
public import P.M51897
public import P.M59165
public import P.M22403

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w920300.w209100
open w357961 w357961.w904492 w357961.w080701 w903466

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {F G : K[X]} {𝔟 : w657597 M}

theorem w040653 (hFG : IsCoprime F G) (hδ : 1 ≤ w555703 F G) (w028456 : 𝔟.w015542) (s : OnePoint K) (z : M.F) :
    (w698702 s (w555703 F G) (w465446 (w689577 F G s) F G) : ℝ) * 𝔟.v748064 (w004295 (w689577 F G s)) z ≤
      (w374343 F G (w555703 F G) 𝔟).v748064 (w004295 s)
        ((w698702 s (w555703 F G) (w465446 (w689577 F G s) F G) : ℝ≥0) • z) := by
  exact w724293.w460515
    (fun _ _ _ hFG hδ w028456 hψ z => w805619.w117524 hFG hδ w028456 hψ z) hFG hδ w028456 s z

end w920300.w209100
