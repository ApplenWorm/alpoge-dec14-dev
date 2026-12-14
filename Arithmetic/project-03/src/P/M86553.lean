import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w332161

open Polynomial IsLocalRing

variable {O F : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F]

lemma w403806 {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O))) : Irreducible h :=
  hm.irreducible_of_irreducible_map (residue O) h hr

lemma w091573 {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O))) :
    h.degree ≠ 0 := by
  have := Polynomial.degree_pos_of_irreducible hr
  rw [hm.degree_map] at this
  exact this.ne'

omit [IsDomain O] [IsDiscreteValuationRing O] in
lemma v950772 {h : O[X]} (hm : h.Monic) : Algebra.IsIntegral O (AdjoinRoot h) := by
  have := (AdjoinRoot.powerBasis' hm).finite
  infer_instance

def v687809 (h : O[X]) :
    AdjoinRoot h ⧸ (maximalIdeal O).map (AdjoinRoot.of h) ≃+* AdjoinRoot (h.map (residue O)) :=
  AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot (maximalIdeal O) h

lemma v376905 {h : O[X]} (hr : Irreducible (h.map (residue O))) :
    ((maximalIdeal O).map (AdjoinRoot.of h)).IsMaximal := by
  have : Fact (Irreducible (h.map (residue O))) := ⟨hr⟩
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField (Field.toIsField _) (v687809 h).toMulEquiv

lemma v633342 {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O)))
    (M : Ideal (AdjoinRoot h)) (hM : M.IsMaximal) :
    M = (maximalIdeal O).map (AdjoinRoot.of h) := by
  have := v950772 hm
  have hc : (M.comap (algebraMap O (AdjoinRoot h))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ (Algebra.IsIntegral.isIntegral) M
  have he := IsLocalRing.eq_maximalIdeal hc
  have hle : (maximalIdeal O).map (AdjoinRoot.of h) ≤ M := by
    rw [Ideal.map_le_iff_le_comap, ← AdjoinRoot.algebraMap_eq, he]
  exact ((v376905 hr).eq_of_le hM.ne_top hle).symm

end w332161

theorem w332161 : v761457 := by
  intro O F _ _ _ _ _ _ h hm hr
  have hI := w332161.w403806 hm hr
  refine ⟨(hm.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hI, ?_⟩
  have hdom : IsDomain (AdjoinRoot h) := AdjoinRoot.isDomain_of_prime hI.prime
  set J := (IsLocalRing.maximalIdeal O).map (AdjoinRoot.of h) with w513829
  have w812727 : J.IsMaximal := w332161.v376905 hr
  have hloc : IsLocalRing (AdjoinRoot h) :=
    IsLocalRing.of_unique_max_ideal ⟨J, w812727, fun M hM => w332161.v633342 hm hr M hM⟩
  have w602171 : J = IsLocalRing.maximalIdeal (AdjoinRoot h) := IsLocalRing.eq_maximalIdeal w812727
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero (w332161.w091573 hm hr)
  have hmem : AdjoinRoot.of h ϖ ∈ J := Ideal.mem_map_of_mem _ hϖ.not_isUnit
  have w581550 : ¬IsField (AdjoinRoot h) := by
    intro hf
    have w713276 : AdjoinRoot.of h ϖ ≠ 0 := by
      rw [← map_zero (AdjoinRoot.of h)]
      exact hinj.ne hϖ.ne_zero
    obtain ⟨y, hy⟩ := hf.mul_inv_cancel w713276
    exact w812727.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (IsUnit.of_mul_eq_one _ hy))
  have w300189 : (IsLocalRing.maximalIdeal (AdjoinRoot h)).IsPrincipal := by
    rw [← w602171, w513829, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
      Ideal.map_span, Set.image_singleton]
    exact ⟨⟨_, rfl⟩⟩
  have w257657 : IsDiscreteValuationRing (AdjoinRoot h) :=
    ((IsDiscreteValuationRing.TFAE (AdjoinRoot h) w581550).out 5 1).1 w300189
  refine ⟨hdom, w257657, w602171, fun hp => ?_⟩
  have : Fact (Irreducible (h.map (IsLocalRing.residue O))) := ⟨hr⟩
  have := (AdjoinRoot.powerBasis hr.ne_zero).finite
  have : PerfectField (AdjoinRoot (h.map (IsLocalRing.residue O))) :=
    Algebra.IsAlgebraic.perfectField (IsLocalRing.ResidueField O)
  exact PerfectField.of_ringEquiv
    ((w332161.v687809 h).symm.trans (Ideal.quotEquivOfEq w602171))

end w439130.w285463
