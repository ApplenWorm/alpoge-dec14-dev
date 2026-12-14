module
public import P.M61030
public import Mathlib.RingTheory.KrullDimension.Polynomial

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w731699
open AlgebraicGeometry Order

private theorem w773191 (R : Type) [CommRing R] [Ring.DimensionLEOne R] : ringKrullDim R ≤ 1 := by
  have : Ring.KrullDimLE 1 R := Ring.KrullDimLE.mk₁ fun I hI => by
    by_cases h : I = ⊥
    · subst h
      exact Or.inl ⟨⟨hI, le_rfl⟩, fun _ _ _ => bot_le⟩
    · exact Or.inr (Ring.DimensionLEOne.maximalOfPrime h hI)
  exact_mod_cast Ring.krullDimLE_iff.1 this

private theorem v922516 {R S : Type*} [CommRing R] [CommRing S] [IsNoetherianRing R]
    (hR : ringKrullDim R ≤ 1) (f : R →+* S) (hf : f.FiniteType) : ringKrullDim S < ⊤ := by
  letI := f.toAlgebra
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hf
  refine (ringKrullDim_le_of_surjective (g : MvPolynomial (Fin n) R →+* S) hg).trans_lt ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Nat.card_eq_fintype_card, Fintype.card_fin]
  refine lt_of_le_of_lt (add_le_add hR le_rfl) ?_
  have h1 : (1 : WithBot ℕ∞) + (n : WithBot ℕ∞) = (((1 + n : ℕ) : ℕ∞) : WithBot ℕ∞) := by push_cast; rfl
  rw [h1]
  exact WithBot.coe_lt_coe.2 (ENat.coe_lt_top _)

private theorem w710190 {X ι : Type*} [TopologicalSpace X] (t : Finset ι)
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i ∈ t, x ∈ U i)
    (hdim : ∀ i ∈ t, topologicalKrullDim (U i) < ⊤) : topologicalKrullDim X < ⊤ := by
  refine lt_of_le_of_lt (b := t.sup fun i => topologicalKrullDim (U i)) ?_
    ((Finset.sup_lt_iff bot_lt_top).2 hdim)
  rw [topologicalKrullDim, krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.isIrreducible.nonempty
  obtain ⟨i, hi, hxi⟩ := hcov x
  have he := (hU i).isOpenEmbedding_subtypeVal
  let Z' : TopologicalSpace.IrreducibleCloseds (U i) :=
    ⟨Subtype.val ⁻¹' (Z : Set X), ⟨⟨⟨x, hxi⟩, hx⟩, Z.isIrreducible.isPreirreducible.preimage he⟩,
      Z.isClosed.preimage continuous_subtype_val⟩
  have w512847 : TopologicalSpace.IrreducibleCloseds.map Subtype.val he.continuous Z' = Z := by
    refine TopologicalSpace.IrreducibleCloseds.ext ?_
    rw [TopologicalSpace.IrreducibleCloseds.coe_map]
    change closure (Subtype.val '' (Subtype.val ⁻¹' (Z : Set X))) = Z
    rw [Subtype.image_preimage_coe]
    refine subset_antisymm (closure_minimal Set.inter_subset_right Z.isClosed) ?_
    rw [Set.inter_comm]
    exact subset_closure_inter_of_isPreirreducible_of_isOpen Z.isIrreducible.isPreirreducible (hU i) ⟨x, hx, hxi⟩
  calc (coheight Z : WithBot ℕ∞) = coheight Z' := by rw [← w512847, he.coheight_map]
    _ ≤ topologicalKrullDim (U i) := coheight_le_krullDim Z'
    _ ≤ t.sup fun i => topologicalKrullDim (U i) := Finset.le_sup (f := fun i => topologicalKrullDim (U i)) hi

theorem w098068 : w496869 := by
  intro X R _ _ _ h hh hc
  haveI := hh
  have hR := w773191 R
  have hV : ∀ V : X.affineOpens, topologicalKrullDim ((V : X.Opens) : Set X) < ⊤ := by
    intro V
    have hft := LocallyOfFiniteType.finiteType_appLE h (isAffineOpen_top (Spec (.of R))) V.2 (by simp)
    have hψ := hft.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm.surjective)
    have hS := v922516 hR _ hψ
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hS
    change topologicalKrullDim (Spec Γ(X, V.1)) < ⊤ at hS
    rwa [← IsHomeomorph.topologicalKrullDim_eq _ V.2.isoSpec.hom.homeomorph.isHomeomorph] at hS
  obtain ⟨t, ht⟩ := hc.isCompact_univ.elim_finite_subcover (fun V : X.affineOpens => ((V : X.Opens) : Set X))
    (fun V => V.1.isOpen) fun x _ => by
      obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
      exact Set.mem_iUnion.2 ⟨⟨W, hW⟩, hxW⟩
  exact w710190 t _ (fun V => V.1.isOpen)
    (fun x => by
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
      exact ⟨i, hi, hxi⟩) fun V _ => hV V

end w439130.w611278.w561494.w731699
