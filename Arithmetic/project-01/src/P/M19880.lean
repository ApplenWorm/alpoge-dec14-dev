module
public import P.M18511

@[expose] public section

noncomputable section

namespace w439130.w611278

open IntermediateField Algebra

private theorem w004934 {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] [Algebra E E']
    [Algebra K E'] [IsScalarTower K L E'] [IsScalarTower K E E']
    (h : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range (algebraMap E E')) = ⊤) :
    Algebra.IsAlgebraic E E' := by
  have hle : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range (algebraMap E E')) ≤
      (algebraicClosure E E').toSubfield := by
    rw [Subfield.closure_le]
    rintro x (⟨l, rfl⟩ | ⟨e, rfl⟩)
    · exact mem_algebraicClosure_iff.2
        (((Algebra.IsAlgebraic.isAlgebraic (R := K) l).algebraMap (A := E')).tower_top E)
    · exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap e)
  rw [h] at hle
  exact ⟨fun x => mem_algebraicClosure_iff.1 (hle (Subfield.mem_top x))⟩

private theorem w970693 {K E : Type} [Field K] [Field E] [Algebra K E]
    (T : Set E) (hT : IntermediateField.adjoin K T = ⊤) :
    IsFractionRing (Algebra.adjoin K T) E := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
  · refine isUnit_iff_ne_zero.2 fun h => nonZeroDivisors.coe_ne_zero y (Subtype.ext ?_)
    simp at h
  · have hz : z ∈ IntermediateField.adjoin K T := hT ▸ IntermediateField.mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hz
    by_cases h0 : s = 0
    · exact ⟨(0, 1), by simp [h0]⟩
    · refine ⟨(⟨r, hr⟩, ⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero ?_⟩), ?_⟩
      · exact fun h => h0 (congrArg Subtype.val h)
      · simp [div_mul_cancel₀ r h0]
  · have : x = y := Subtype.ext (by simpa using hxy)
    rw [this]

private theorem w832320 {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] [Algebra E E']
    [Algebra K E'] [IsScalarTower K L E'] [IsScalarTower K E E'] [Algebra.IsAlgebraic E E'] :
    Algebra.trdeg K E = Algebra.trdeg L E' := by
  have h1 := trdeg_add_eq K L (A := E')
  have h2 := trdeg_add_eq K E (A := E')
  rw [trdeg_eq_zero_iff.2 (inferInstance : Algebra.IsAlgebraic K L), zero_add] at h1
  rw [trdeg_eq_zero_iff.2 (inferInstance : Algebra.IsAlgebraic E E'), add_zero] at h2
  rw [h2, h1]

theorem w341339 : w049351 := by
  intro g K L E E' _ _ _ _ _ _ _ _ φ hφ ⟨m₁⟩
  classical
  obtain ⟨hsq, -, w005232⟩ := hφ
  let : Algebra E E' := φ.toAlgebra
  let : Algebra K E' := ((algebraMap L E').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K E E' :=
    IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hsq x).symm
  have : Algebra.IsAlgebraic E E' := w004934 (K := K) w005232
  have w592256 : Algebra.trdeg K E = g := by
    rw [w832320 (L := L) (E' := E'), ← m₁.isTranscendenceBasis.cardinalMk_eq_trdeg,
      Cardinal.mk_fin]
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K E
  have hcard : Cardinal.mk s = g := by rw [hs.cardinalMk_eq_trdeg, w592256]
  obtain ⟨eqv⟩ := Cardinal.mk_eq_nat_iff.1 hcard
  set t : Fin g → E := fun j => (eqv.symm j : E)
  have ht : IsTranscendenceBasis K t := hs.comp_equiv eqv.symm
  have w647383 := ht.isAlgebraic_field
  generalize hF : IntermediateField.adjoin K (Set.range t) = F at w647383
  have : Algebra.IsAlgebraic F E' := Algebra.IsAlgebraic.trans F E E'
  have : Algebra.FiniteType L m₁.ring := (Subalgebra.fg_iff_finiteType _).1 m₁.w045900
  have := m₁.isFractionRing
  have : Algebra.EssFiniteType m₁.ring E' :=
    Algebra.EssFiniteType.of_isLocalization E' (nonZeroDivisors m₁.ring)
  have : Algebra.EssFiniteType L E' := Algebra.EssFiniteType.comp L m₁.ring E'
  have : Algebra.EssFiniteType K E' := Algebra.EssFiniteType.comp K L E'
  have : Algebra.EssFiniteType F E' := Algebra.EssFiniteType.of_comp K F E'
  have : Module.Finite F E' := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have : Module.Finite F E :=
    FiniteDimensional.of_injective (IsScalarTower.toAlgHom F E E').toLinearMap φ.injective
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := F) (M := E)
  set T : Finset E := Finset.univ.image t ∪ S
  have hT : IntermediateField.adjoin K (T : Set E) = ⊤ := by
    rw [_root_.eq_top_iff]
    rintro e -
    have w444788 : F ≤ IntermediateField.adjoin K (T : Set E) :=
      hF ▸ IntermediateField.adjoin.mono _ _ _ (by rintro x ⟨j, rfl⟩; simp [T])
    have he : e ∈ Submodule.span F (S : Set E) := hS ▸ Submodule.mem_top
    induction he using Submodule.span_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ (by simp [T, hx])
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul f x _ hx => rw [Algebra.smul_def]; exact mul_mem (w444788 f.2) hx
  exact ⟨{ ring := Algebra.adjoin K (T : Set E)
           w045900 := ⟨T, rfl⟩
           isFractionRing := w970693 _ hT
           coord := fun j => ⟨t j, Algebra.subset_adjoin (by simp [T])⟩
           isTranscendenceBasis := ht
           coeff := 1
           coeff_ne_zero := one_ne_zero }⟩

end w439130.w611278
