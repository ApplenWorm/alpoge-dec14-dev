module
public import Q.M04138
public import Q.M01956
public import Mathlib.GroupTheory.Perm.ViaEmbedding

@[expose] public section

namespace w933934
open Finset w552359
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section

def w313531 {X X' H : Type} (ε : X' × H ≃ X) (pm : H → Equiv.Perm X') (fl : Equiv.Perm H) :
    Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
@[simp] lemma w213217 {X X' H : Type} (ε : X' × H ≃ X) (pm fl o u) :
    w313531 ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by
  simp [w313531]

def w000517 {D H : Type} (port : D × Bool ↪ H) (p : (D × Bool) × H) (b : Bool) : H :=
  cond b (port p.1) p.2

end
end w933934
