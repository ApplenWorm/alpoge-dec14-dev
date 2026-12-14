import P.M97399
import P.M00745
set_option autoImplicit false

namespace w740347.w196953

theorem w683317 : w492923 := by
  intro p k L σ _ _ _ _ _ _ _ z D hp hF C h hC w513829
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  let C' : L →+ L := AddMonoidHom.mk' (fun g => C (g * v511422 D h) / v511422 D h) fun a b => by rw [add_mul, map_add, add_div]
  have e : ∀ g, C' g = C (g * v511422 D h) / v511422 D h := fun _ => rfl
  have lin : ∀ a b, C' (a ^ p * b) = a * C' b := fun a b => by rw [e, e, mul_assoc, hC.lin, mul_div_assoc]
  have mon : ∀ α : σ → Fin p, C' (∏ i, h i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0 := fun α => by
    rw [e, div_eq_iff w513829]
    exact w293400.w223089 hF.dual hC.gen hC.lin hC.mon h α
  exact ⟨C', ⟨w293400.w839729 hC.gen lin mon, lin, mon⟩, fun g => by rw [e, div_mul_cancel₀ _ w513829]⟩

end w740347.w196953
