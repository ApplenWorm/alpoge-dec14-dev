import P.M36587
import P.M10301
import P.M41756
set_option autoImplicit false

noncomputable section
namespace w258468.w824401
open IntermediateField GT Set w803620 w803620.w648632
open w848704 (w687479)
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [CharZero k]
section
variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] {m : ℕ}

theorem w862327 (w676138 : w803620.w846000) (w790521 : w803620.w992987) (w761743 : w803620.w942037) (j : K →ₐ[k] L) (w281695 : v775441 k K) (fr : w803620.v810589 F j) (h : v080436 k K m) : v080436 F L m := by
  have := w684624 k F
  obtain ⟨σ, _, _, z, D, w357546, g, w586492, hg⟩ := h
  have w995763 : IsTranscendenceBasis F (j ∘ z) :=
    (w897264.w774972 j w357546.tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (w897264.v784864 j w357546.tb fr.1)
  obtain ⟨D', w605472, -⟩ := (w676138 F L (w465195.w077518 j fr.1 w357546.fg) σ _ w995763).1
  have r : ∀ a ∈ w392597 D m, j a ∈ w392597 D' m := fun a ha => (w790521 k F L K j w281695 fr σ z D D' m w357546 w605472).ge (Submodule.subset_span ⟨a, ha, rfl⟩)
  have a1 := r g (w093127.2 fun O o => (hg O o).mono ((inv_le_one₀ (w414510 z O)).2 (w017923 z O)))
  have a2 := fun i => r (z i * g) (w093127.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (w414510 z O)).2 ((w647261 z O i).trans_eq (one_mul _).symm)))
  have w271445 : j g ≠ 0 := (map_ne_zero j).2 w586492
  refine (w761743 F L w605472.fg σ _ D' w605472 m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, a1, w271445⟩,
    w057683 (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, a2 i, _, a1, ?_⟩)) w995763.isAlgebraic_field⟩
  rw [map_mul, mul_div_cancel_right₀ _ w271445]
  rfl

theorem w924040 (w676138 : w803620.w846000) (w790521 : w803620.w992987) (w761743 : w803620.w942037) (j : K →ₐ[k] L) (f : v021549 k K) (w281695 : v775441 k K) (fr : w803620.v810589 F j) (h : v080436 F L m) : v080436 k K m := by
  classical
  have := w684624 k F
  obtain ⟨σ, _, z, tb⟩ := w897264.w163539 f
  have := Fintype.ofFinite σ
  have w995763 : IsTranscendenceBasis F (j ∘ z) :=
    (w897264.w774972 j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (w897264.v784864 j tb fr.1)
  obtain ⟨D, w357546, -⟩ := (w676138 k K f σ z tb).1
  obtain ⟨D', w605472, -⟩ := (w676138 F L (w465195.w077518 j fr.1 f) σ _ w995763).1
  have e := w790521 k F L K j w281695 fr σ z D D' m w357546 w605472
  obtain ⟨n0, al⟩ := (w761743 F L w605472.fg σ _ D' w605472 m).2.2.2.1.1 h
  have n1 : w392597 D m ≠ ⊥ := fun b => n0 (by rw [e, b]; simp)
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 n1
  refine (w761743 k K f σ z D w357546 m).2.2.2.1.2 ⟨n1, w877883 (F := F) j _ (w057683 (adjoin_le_iff.2 ?_) al)
    (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ)) fr.2⟩
  have q : ∀ y ∈ w392597 D' m, y / j u ∈ adjoin F (range (j.comp (adjoin k {a | ∃ g ∈ w392597 D m, ∃ g' ∈ w392597 D m, a = g / g'}).val)) := fun y hy =>
    w972899 _ (fun c => IntermediateField.algebraMap_mem _ c) (by
      rintro _ ⟨a, ha, rfl⟩
      exact subset_adjoin _ _ (mem_range.2 ⟨⟨a / u, subset_adjoin _ _ (mem_setOf.2 ⟨a, ha, u, hu, rfl⟩)⟩, map_div₀ j a u⟩)) (e.le hy)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [← div_div_div_cancel_right₀ ((map_ne_zero j).2 u0) a b]
  exact div_mem (q a ha) (q b hb)
end

theorem w085229 (w676138 : w803620.w846000) (w401430 : w803620.w357598) (w790521 : w803620.w992987) (w761743 : w803620.w942037) (w448229 : w803620.w157879) [Algebra w687479 k] {n m w : ℕ} (f : v021549 k K) (w281695 : v775441 k K)
    (t : Algebra.trdeg k K = n) (m0 : 0 < m) (h : v080436 k K m) (hw : (n + 2) * (m + 1) ^ 2 ≤ w) : w892023 k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, w815761⟩ := w852492.v452872 w687479 f w281695
  have := w684624 w687479 k₁
  exact (v159054 w676138 w401430 w790521 w761743 K₁.val f₂ w815761 fr w).1 (v929462 w761743 w448229 f₁ m0 (fr.2.symm.trans t) (w924040 w676138 w790521 w761743 K₁.val f₂ w815761 fr h)
    ((Nat.le.intro (k := m * m + n * m + n + m + 1) (by ring)).trans hw))

theorem w162415 (w676138 : w803620.w846000) (w401430 : w803620.w357598) (w790521 : w803620.w992987) (w761743 : w803620.w942037) (w448229 : w803620.w157879) : w258468.w290664 := by
  intro k K _ _ _ _ fg σ _ _ z D w357546 w281695 m m0 lv w hw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra w687479 F) := by
    have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : w687479 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := w684624 k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := w401430.2 k K fg F
  exact w038678 w761743 ((v159054 w676138 w401430 w790521 w761743 j fg w281695 fr w).2 (w085229 w676138 w401430 w790521 w761743 w448229 (w465195.w077518 j fr.1 fg) (w401430.1 k F L K j fg w281695 fr).1
    (fr.2.trans (w357546.tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ))) m0 (w862327 w676138 w790521 w761743 j w281695 fr lv) hw)) w357546
end w258468.w824401
