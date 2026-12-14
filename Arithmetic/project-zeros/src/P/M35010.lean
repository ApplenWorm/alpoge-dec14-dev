module

public import P.M96896

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w219305
open v747052 v747052.Sub w322504
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

section w599178
variable {M : v747052.{u} R} {A B : M.Sub κ} {hBA : B ≤ A}

omit [Fintype ι] in
theorem w075339 {S : (v747052.v728589 A B hBA).Sub ι} (x : ι → A.1) :
    (fun i => Submodule.Quotient.mk (x i)) ∈ S.1 ↔
      (fun p : ι × κ => (x p.1).1 p.2) ∈ (w062822 S).1 :=
  ⟨fun h => ⟨fun i => (x i).2, h⟩, fun ⟨_, h⟩ => h⟩
omit [Fintype ι] in
theorem v153612 (y : ι → (v747052.v728589 A B hBA).W) :
    ∃ x : ι → A.1, y = fun i => Submodule.Quotient.mk (x i) := by
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (y i)
  exact ⟨x, funext fun i => (hx i).symm⟩
end w599178

variable {M : w322504.{u} R} (C : M.w392143) {f : M.tov747052.w775052} (hf : ∀ j, (C.c j).v945542 f ≤ C.c j)
include hf

end w219305

end w357961
