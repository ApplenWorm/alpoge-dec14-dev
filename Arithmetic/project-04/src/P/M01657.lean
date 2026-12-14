import P.M00897
import P.M74901
import P.M13548

set_option autoImplicit false
set_option linter.all false
namespace w258468.w795754.V
open IntermediateField Set Filter w803620 w803620.w695254 w740347.w196953.J w232442.w654792
open w740347.w821864 (w682062 w696482 v035323)
open w740347.w821864.w961996
open w848704 (w687479)

theorem w357368 (w676138 : w803620.w846000) (pow : w803620.w896348) (w632206 : w803620.w868753) (w761743 : w803620.w942037) (w152994 : w258468.V.w264206) : w258468.V.w259702 := by
  intro va Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D w442252 tb hD w281695 gt
  have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := w740347.w821864.v144078 (k := w687479)
  have := w684624 w687479 Ω
  have top := va (Fintype.card κ) Ω R (y ∘ (Fintype.equivFin κ).symm) (D ∘ (Fintype.equivFin κ).symm) hD.fg w281695
    (hD.tb.comp_equiv _) (Matrix.ext fun a b => (hD.dual _ _).trans
      ((if_congr (Fintype.equivFin κ).symm.apply_eq_iff_eq rfl rfl).trans Matrix.one_apply.symm)) gt _ le_rfl
  have nm := v952775 (Fintype.card κ)
  have w702372 : 0 < 2 ^ 2 ^ (Fintype.card κ + 12) := Nat.two_pow_pos _
  generalize 2 ^ 2 ^ (Fintype.card κ + 12) = l at top nm w702372
  obtain ⟨g, z, w586492, hz, w317680, w337609⟩ := w546738 hD.fg hD.tb (w392597 D l) (eq_top_iff.2 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, v675756 _ ha, b, v675756 _ hb, rfl⟩)))) fun sj => w106561.2 fun O o => (w408590 o.1 sj o.2).elim
  obtain ⟨s, s1, F, ⟨hF, hM⟩, hh⟩ := w152994 Ω R τ κ t y D w442252 tb hD w281695 gt W hW z l w702372 g w586492 (w398686 tb w317680) hz
  obtain ⟨r, ψ, h, li, hψ, h0, h1, H⟩ := v537254 w676138 pow w632206 w442252 tb hD w281695 hW (w761743 Ω R hD.fg κ y D hD _).1 s1 hF hh hM
  refine ⟨_, Nat.succ_pos _, nm, r, ψ, w448229 li w337609 h0 (mul_one h ▸ h1 1 (Or.inl rfl)) fun i => h1 _ (Or.inr ⟨i, rfl⟩), hψ, ?_⟩
  rw [zero_add]
  exact H

end w258468.w795754.V
