module

public import P.M55308
public import P.M17746

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace w791443
variable {T : Type} [Preorder T] (τ : w791443 T)

theorem w719132 : Nonempty τ.Real :=
  let ⟨P⟩ := τ.w186651
  let ⟨_, ⟨e⟩⟩ := P.N.w361804 P.w050328
  P.w719132 e

end w791443

end w357961
