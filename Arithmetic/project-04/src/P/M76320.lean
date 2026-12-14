import P.M43977
import P.M97993

set_option autoImplicit false
namespace w803620.w186228
open w848704 (w687479)

theorem w059068 : w803620.w852138 := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g M x Ψ a X l e h δ lam W ρ w c c₀ w085426 sub top ch w847787 w492572 w959335 hρ γ hγ v w573381
  letI : Algebra w687479 K := ((algebraMap F K).comp (algebraMap w687479 F)).toAlgebra
  haveI : IsScalarTower w687479 F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower w687479 K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply w687479 F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  obtain rfl := ch.mon.1
  exact w599178.w621995 tb f g (fun _ m => Submodule.subset_span m) w085426.one.1 w085426.mul w085426.wr w085426.ext sub top ch.ne.1 ch.ne.2 ch.mem.1 ch.mem.2 ch.mon.2 w847787 w492572 w959335.2 hρ γ hγ v w573381

end w803620.w186228
