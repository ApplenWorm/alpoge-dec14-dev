import P.M55354
import P.M46801
import P.M45353
set_option autoImplicit false

noncomputable section
namespace w258468.w042239
open IntermediateField GT Set w803620 w803620.w648632
open w848704 (w687479)
theorem w016901 (w676138 : w803620.w846000) (w807418 : w803620.w825979) (w790521 : w803620.w992987) (w761743 : w803620.w942037) {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Algebra w687479 k] {n m : ℕ} (h : w258468.w954675 n m)
    (w281695 : v775441 k K) (t : Algebra.trdeg k K = n) (gt : w909576 k K) : v080436 k K m := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, w815761⟩ := w852492.v452872 w687479 gt.1 w281695
  have := w684624 w687479 k₁
  exact w258468.w824401.w862327 w676138 w790521 w761743 K₁.val w815761 fr (h k₁ K₁ f₁ w815761 (fr.2.symm.trans t) (w807418 k₁ k K K₁ K₁.val f₂ fr gt))
theorem w728312 (w676138 : w803620.w846000) (sub : w803620.w456900) (w807418 : w803620.w825979) (w401430 : w803620.w357598) (w790521 : w803620.w992987) (w761743 : w803620.w942037) : w258468.w784154 := by
  rintro ⟨f, cf, hf⟩
  obtain ⟨c, cc, hc⟩ := w842031 (H := w258468.w954675) (fun d m j w271445 h k K _ _ _ _ _ fg w281695 t gt => by
    have l := h k K fg w281695 t gt
    obtain ⟨σ, _, _, z, D, w357546, -⟩ := id l
    exact ((w761743 k K w357546.fg σ z D w357546 m).2.2.2.2.1 l).1 j w271445) cf hf
  refine ⟨c, cc, fun n => ⟨(hc n).1, fun k K _ _ _ _ w281695 le gt => ?_⟩⟩
  obtain ⟨d, z, -, -, -, tb, -⟩ := gt.2
  have t : Algebra.trdeg k K = d := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin d)
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra w687479 F) := by
    have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : w687479 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := w684624 k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := w401430.2 k K gt.1 F
  exact w258468.w824401.w924040 w676138 w790521 w761743 j gt.1 w281695 fr (w016901 w676138 w807418 w790521 w761743 ((hc n).2 d (Nat.cast_le.1 (t.ge.trans le))) (w401430.1 k F L K j gt.1 w281695 fr).1 (fr.2.trans t)
    (sub k F L K j gt (w465195.w077518 j fr.1 gt.1) (w465195.w735673 _ fr.1)))
end w258468.w042239
