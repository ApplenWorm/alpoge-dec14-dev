module
public import P.M69624
import P.M09162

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

theorem w166518.w186651 {τ : w791443 T} (R : τ.w166518) : Nonempty τ.w161366 := by
  have hO (φ : ℝ) : R.v027228.w333826.w206993 φ Unit = R.v129527 φ := by rw [R.w543586, v747052.Sub.w972527]
  have hatom : (fun p : T × ℝ => R.U p.1 ⊔ R.v027228.w333826.w206993 p.2 Unit) = R.v027228.U :=
    funext fun p => by rw [hO]; rfl
  have hgen : R.v027228.w333826.v893965 fun p : T × ℝ => R.U p.1 ⊔ R.v027228.w333826.w206993 p.2 Unit :=
    (congrArg (R.v027228.w333826.v893965 (A := T × ℝ)) hatom).mpr R.v027228.gen
  exact ⟨{
    N := R.v027228.w333826
    w050328 := R.w050328
    U := R.U
    mono := R.mono
    w231934 := fun φ => (hO φ).symm
    gen := hgen
    shift := fun ϑ φ l => by
      have e : (⟨_, hgen.1 (l, φ)⟩ : R.v027228.w333826.L Unit) = ⟨_, R.v027228.gen.1 (l, φ)⟩ :=
        Subtype.ext (congrFun hatom (l, φ))
      rw [e, hO]
      exact (R.v027228.w604986 ϑ (l, φ) _).trans (R.w025274 ϑ (l, φ))
    value := fun φ ρ κ _ _ v l => by rw [R.w543586]; exact R.w778348 φ v l }⟩

theorem w186651 : Nonempty τ.w161366 :=
  τ.w958036.elim fun R => R.w186651
end w791443

end w357961
