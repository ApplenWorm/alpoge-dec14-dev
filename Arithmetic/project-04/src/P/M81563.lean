import P.M61470
import P.M37428

set_option autoImplicit false
namespace w258468.w436639.C
open w848704 (w687479)

theorem w072863 : w258468.C.w981201 := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g N x Ψ ι τ Θ a b u m w lam W ac w774703 ⟨o, top, q, X, ch, w511153⟩ hb w959335
  letI : Algebra w687479 K := ((algebraMap F K).comp (algebraMap w687479 F)).toAlgebra
  haveI : IsScalarTower w687479 F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower w687479 K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply w687479 F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  exact v044035 ac.one.1 ac.mul tb f g ac.ext ac.one.2.1 ac.one.2.2 w774703 o top (fun _ => rfl) ch w511153 hb w959335.2

end w258468.w436639.C
