import P.M86899
import P.M52101

set_option autoImplicit false
namespace w258468.w374255
open MvPolynomial Set

theorem v784864 {k L ι : Type} [Field k] [IsAlgClosed k] [Field L] [Fintype ι] (ψ : k →+* L) (y : ι → k) (n : ℕ) (t : L) (H : w341306.w618655.w851393 n (ψ ∘ y) t) : t ∈ ψ.range := by
  obtain ⟨a, a0, v, h⟩ := H
  choose P _ e using v
  obtain rfl : (fun i => ψ (aeval y (P i))) = a := funext fun i => (v751435 ψ y (P i)).trans (e i)
  exact v485831 ψ (a := fun i => aeval y (P i)) (fun z => a0 (funext fun i => (congrArg ψ (congrFun z i)).trans (map_zero ψ))) h

theorem w142557 (grw : w258468.w659161) : w258468.w332352 := by
  intro k K _ _ _ _ _ φ ι _ y ψ
  clear_value ψ
  have al := v784864 ψ y
  refine ⟨al, fun σ _ => ⟨fun n P ⟨a, h, e⟩ => ?_, fun e he Q => ?_⟩⟩
  · choose b hb using fun w => RingHom.mem_range.1 (al n _ (h w))
    obtain rfl : (fun w => ψ (b w)) = a := funext hb
    exact ⟨_, v957260 b, e.trans (v182749 ψ b).symm⟩
  · have m : MapsTo ψ (range y ∪ range e) (range (ψ ∘ y) ∪ range (ψ ∘ e)) := fun x hx =>
      Or.imp (fun ⟨i, u⟩ => ⟨i, congrArg ψ u⟩) (fun ⟨i, u⟩ => ⟨i, congrArg ψ u⟩) hx
    filter_upwards [Filter.eventually_ge_atTop Q.totalDegree, (Filter.eventually_all_finset Q.support.powerset).2 fun T _ =>
      ((grw ℂ ι (ψ ∘ y) (ψ (∑ α ∈ T, Q.coeff α))).2 (ψ ∘ e)).2 (v159054 ψ m (he.isAlgebraic _))] with n d h
    obtain ⟨a, a1, a2⟩ := rep Q d
    refine ⟨fun w => ψ (a w), fun w => ?_, (congrArg (map ψ) a2).trans (v182749 ψ a)⟩
    obtain ⟨T, t, u⟩ := a1 w
    exact (congrArg (fun x => w341306.w618655.w851393 n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (ψ x)) u).mpr (h T t)
end w258468.w374255
