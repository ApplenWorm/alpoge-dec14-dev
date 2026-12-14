import P.M33989
import P.M64018
import P.M86787
import P.M53824
set_option autoImplicit false

noncomputable section
namespace w258468.w460094.W
open IntermediateField GT Set w803620 w803620.w648632
open w848704 (w687479)

theorem top (w676138 : w803620.w846000) (sub : w803620.w456900) (w807418 : w803620.w825979) (w401430 : w803620.w357598) (w790521 : w803620.w992987) (w761743 : w803620.w942037) (w448229 : w803620.w157879) : w258468.W.w424917 := by
  rintro ⟨f, fb, hf⟩
  obtain ⟨M, M0, w618418⟩ : ∃ M : ℕ → ℕ, M 0 = 1 ∧ ∀ n, M (n + 1) = f n (M n) * M n :=
    ⟨fun n => Nat.rec 1 (fun n p => f n p * p) n, rfl, fun _ => rfl⟩
  have up : ∀ d m j, 0 < j → w258468.w954675 d m → w258468.w954675 d (j * m) := fun d m j w271445 h k K _ _ _ _ _ fg w281695 t gt => by
    have l := h k K fg w281695 t gt
    obtain ⟨σ, _, _, z, D, w357546, -⟩ := id l
    exact ((w761743 k K w357546.fg σ z D w357546 m).2.2.2.2.1 l).1 j w271445
  have hM : ∀ n, 0 < M n ∧ ∀ d < n, w258468.w954675 d (M n) := fun n => by
    induction n with
    | zero => exact ⟨M0 ▸ one_pos, fun d o => absurd o d.not_lt_zero⟩
    | succ n ih =>
      obtain ⟨w085608, h⟩ := hf n _ ih.1 ih.2
      rw [w618418]
      refine ⟨Nat.mul_pos w085608 ih.1, fun d o => ?_⟩
      rcases (Nat.lt_succ_iff.1 o).lt_or_eq with o | rfl
      · exact up d _ _ w085608 (ih.2 d o)
      · rw [mul_comm]
        exact up d _ _ ih.1 h
  intro n m hm k K _ _ _ _ z D w281695 gt tb du
  have t : Algebra.trdeg k K = n := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)
  have lv : v080436 k K (M (n + 1)) := by
    obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra w687479 F) := by
      have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
      exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
        ⟨(IsAlgClosed.lift : w687479 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
    have := w684624 k F
    obtain ⟨L, _, _, _, _, j, fr⟩ := w401430.2 k K gt.1 F
    exact w258468.w824401.w924040 w676138 w790521 w761743 j gt.1 w281695 fr (w258468.w042239.w016901 w676138 w807418 w790521 w761743 ((hM (n + 1)).2 n n.lt_succ_self) (w401430.1 k F L K j gt.1 w281695 fr).1
      (fr.2.trans t) (sub k F L K j gt (w465195.w077518 j fr.1 gt.1) (w465195.w735673 _ fr.1)))
  have g := w258468.w824401.w162415 w676138 w401430 w790521 w761743 w448229 k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ w281695
    (M (n + 1)) (hM (n + 1)).1 lv m (by rw [Fintype.card_fin]; exact (w236842 fb M0 w618418 n).trans hm)
  refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨x, p, y, q, rfl⟩
  exact ⟨x, y, w258468.w824401.v675756 (w803620.w106561.1 p), w258468.w824401.v675756 (w803620.w106561.1 q), rfl⟩
end w258468.w460094.W
