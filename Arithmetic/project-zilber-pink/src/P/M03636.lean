module
public import P.M33943

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w587673
open w357961 w357961.w080701 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)}

theorem w075389 {N' : Finset (OnePoint (w702044 p))} {s : OnePoint (w702044 p)} (hs : s ∉ N')
    (z : OnePoint (w702044 p) → M.F) (x : M.F) (ξ : w250134 p M) [DecidableEq (OnePoint (w702044 p))] :
    w628217.w943908 (insert s N') (Function.update z s x) ξ = w628217.w943908 N' z ξ + w628217.v748064 s x ξ := by
  unfold w628217.w943908
  rw [Finset.sum_insert hs, Function.update_self]
  have h : ∑ w ∈ N', w628217.v748064 w (Function.update z s x w) ξ = ∑ w ∈ N', w628217.v748064 w (z w) ξ :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)]
  rw [h]
  ring

end w883580.Cone.w587673
