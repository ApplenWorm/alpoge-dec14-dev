import P.M83250
import P.M71253
import P.M60722
import P.M76701
import P.M83381
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Additive in
open w439130.w611278.w864268 (w331436) in
theorem w249175.P.w197654 (top : w439130.w611278.w566884) (mem : w439130.w611278.Dual.w074788) : w249175.w309393 := by
  intro K _ A
  refine ⟨?_, (mem K A).2.imp fun _ h => h.1⟩
  let X : w807688.w589644 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨n, hn⟩ := (w595962.w143598 K X).1
  obtain ⟨H, R, -, -, h⟩ := w595962.w655767 (.inr top) (Module.finrank ℚ K + w807688.dim X)
  obtain ⟨m, -, d, -, c, -⟩ := h (n + (Module.finrank ℚ K + (NumberField.discr K).natAbs)) K X (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    ⟨(Nat.le_add_right _ _).trans (Nat.le_add_left _ _), (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)⟩ fun w E o => hn w E ((Nat.le_add_right _ _).trans_lt o)
  refine ⟨m, ⟨⟨c.domain, c.ratio, c.cover, c.w614925, c.inf_eq, fun R _ e P i j k a b => c.ratio_mul R (toMul P).left i j k a b, fun R _ e P Q j a b o => ?_⟩⟩⟩
  refine Additive.toMul.injective (Over.OverMorphism.ext (w783887.ext (c.affine j) a b fun s => ?_))
  obtain ⟨p, hp⟩ := c.generate j s
  have e1 : w331436 (toMul P).left _ s = w331436 (toMul Q).left _ s :=
    (hp R e (toMul P) a).trans ((congrArg (p.eval₂ e ·) (_root_.funext o)).trans (hp R e (toMul Q) b).symm)
  unfold w331436 at e1
  exact (dite_eq_left a).symm.trans (e1.trans (dite_eq_left b))
