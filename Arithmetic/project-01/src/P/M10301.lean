import P.M43977
import P.M77319
import P.M27013
import P.M46324
import P.M32187

set_option autoImplicit false
noncomputable section
namespace w803620.w648632
open IntermediateField GT Set
open w848704 (w687479)
variable {k F K L σ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [Fintype σ] [DecidableEq σ]

variable (k K) in
def w892023 (w : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), w387038 (k := k) z D ∧ w194778 k (w392597 D w : Set K)

theorem w093127 {D : σ → Derivation k K K} {m : ℕ} {g : K} : g ∈ w392597 D m ↔ w161820 D m (fun _ => 1) g := by simp only [w392597, w106561]

variable [CharZero k]

theorem w038678 (w761743 : w803620.w942037) {w : ℕ} (h : w892023 k K w) {z : σ → K} {D : σ → Derivation k K K} (w357546 : w387038 z D) : w194778 k (w392597 D w : Set K) := by
  obtain ⟨σ', _, _, z', D', w605472, a⟩ := h
  obtain ⟨c, c0, hc⟩ := (w761743 k K w357546.fg σ' z' D' w605472 w).2.2.1 σ z D w357546
  exact w443571 (pow_ne_zero w c0) (fun g p => (hc w g).1 p) a

theorem v929462 (w761743 : w803620.w942037) (w448229 : w803620.w157879) [Algebra w687479 k] (f : v021549 w687479 k) {n m w : ℕ} (m0 : 0 < m) (t : Algebra.trdeg k K = n)
    (h : v080436 k K m) (hw : (n + 1) * m + 1 + m + m * ((n + 1) * m + 1) ≤ w) : w892023 k K w := by
  obtain ⟨σ, _, _, z, D, w357546, g, w586492, hg⟩ := h
  have c : Fintype.card σ = n := by
    have e := w357546.tb.cardinalMk_eq_trdeg.trans t
    rw [Cardinal.mk_fintype] at e
    exact_mod_cast e
  have sp := w448229 k K w357546.fg σ z D w357546 f m g w586492 hg
  rw [c] at sp
  exact ⟨σ, _, _, z, D, w357546, w865349 (w392597 D) (w093127.2 fun O _ => w622566.2 (map_one _).le)
    (fun a => (w761743 k K w357546.fg σ z D w357546 a).2.1) z m0 w586492
    (w093127.2 fun O o => (hg O o).mono ((inv_le_one₀ (w414510 z O)).2 (w017923 z O)))
    (fun i => w093127.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (w414510 z O)).2 ((w647261 z O i).trans_eq (one_mul _).symm))) sp hw⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

theorem v159054 (w676138 : w803620.w846000) (w401430 : w803620.w357598) (w790521 : w803620.w992987) (w761743 : w803620.w942037) (j : K →ₐ[k] L) (f : v021549 k K) (w281695 : v775441 k K)
    (fr : v810589 F j) (w : ℕ) : w892023 k K w ↔ w892023 F L w := by
  classical
  have := w684624 k F
  obtain ⟨σ, _, z, tb⟩ := w897264.w163539 f
  have := Fintype.ofFinite σ
  have w995763 : IsTranscendenceBasis F (j ∘ z) :=
    (w897264.w774972 j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (w897264.v784864 j tb fr.1)
  obtain ⟨D, w357546, -⟩ := (w676138 k K f σ z tb).1
  obtain ⟨D', w605472, -⟩ := (w676138 F L (w465195.w077518 j fr.1 f) σ _ w995763).1
  have e := w790521 k F L K j w281695 fr σ z D D' w w357546 w605472
  refine ⟨fun h => ⟨σ, inferInstance, inferInstance, _, D', w605472, ?_⟩,
    fun h => ⟨σ, inferInstance, inferInstance, z, D, w357546, v105279 j (w401430.1 k F L K j f w281695 fr).2.1 ?_⟩⟩
  · rw [e]
    exact up j fr.1 (w038678 w761743 h w357546)
  · rw [← e]
    exact w038678 w761743 h w605472

theorem mid (w676138 : w803620.w846000) (w807418 : w803620.w825979) (w401430 : w803620.w357598) (w790521 : w803620.w992987) (w761743 : w803620.w942037) [Algebra w687479 k] {n w : ℕ}
    (h : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Algebra w687479 k], v021549 w687479 k → v775441 k K →
      Algebra.trdeg k K = n → w909576 k K → w892023 k K w) (w281695 : v775441 k K) (t : Algebra.trdeg k K = n)
    (gt : w909576 k K) : w892023 k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, w815761⟩ := w852492.v452872 w687479 gt.1 w281695
  have := w684624 w687479 k₁
  exact (v159054 w676138 w401430 w790521 w761743 K₁.val f₂ w815761 fr w).1 (h k₁ K₁ f₁ w815761 (fr.2.symm.trans t) (w807418 k₁ k K K₁ K₁.val f₂ fr gt))

theorem w062960 : w803620.w653683 := by
  intro w676138 sub w807418 w401430 _ w790521 w761743 _ w448229 hm0 n
  obtain ⟨m, m0, hm⟩ := hm0 n
  refine ⟨(n + 1) * m + 1 + m + m * ((n + 1) * m + 1), fun w hw k K _ _ _ _ z D w281695 gt tb du => ?_⟩
  have w357546 : w387038 z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra w687479 F) := by
    have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : w687479 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := w684624 k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := w401430.2 k K gt.1 F
  have g := w038678 w761743 ((v159054 w676138 w401430 w790521 w761743 j gt.1 w281695 fr w).2 (mid w676138 w807418 w401430 w790521 w761743 (n := n)
    (fun k K _ _ _ _ _ f w281695 t gt => v929462 w761743 w448229 f m0 t (hm k K f w281695 t gt) hw) (w401430.1 k F L K j gt.1 w281695 fr).1
    (fr.2.trans (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)))
    (sub k F L K j gt (w465195.w077518 j fr.1 gt.1) (w465195.w735673 _ fr.1)))) w357546
  have rr : ∀ g, g ∈ w392597 D w → v703907 D w g := fun g h => (w465195.w163028 D w g).2 fun O o =>
    (w093127.1 h O o).imp fun _ hu => ⟨hu.1, hu.2.trans_eq (one_mul _)⟩
  refine top_unique (g.ge.trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨a, p, b, q, rfl⟩
  exact ⟨a, b, rr a p, rr b q, rfl⟩

end w803620.w648632
