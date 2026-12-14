import P.M11656

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal

theorem w892570 : w346146 := by
  intro F Ω _ _ _ _ _ A B h ha
  have : IsAlgClosure A Ω := ⟨inferInstance, ha⟩
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap F A).injective
  rw [relfinrank_eq_finrank_of_le h, finrank_eq_fixingSubgroup_index, Subgroup.relIndex,
    ← Subgroup.index_comap_of_surjective _ (f := A.fixingSubgroupEquiv.toMonoidHom) A.fixingSubgroupEquiv.surjective]
  congr 1

theorem w988693 : w672904 := by
  intro F L Ω _ _ _ _ _ _ _ hc y hy ha σ
  have : IsAlgClosure L⟮y⟯ Ω := ⟨hc, ha⟩
  let e := (RatFunc.algEquivOfTranscendental y hy).toRingEquiv
  let ρ : RatFunc L ≃+* RatFunc L := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ.toRingEquiv)
  have he : ∀ g : Polynomial L, algebraMap L⟮y⟯ Ω (e (algebraMap _ _ g)) = Polynomial.aeval y g := fun g => by
    change algebraMap L⟮y⟯ Ω (RatFunc.algEquivOfTranscendental y hy _) = _
    rw [RatFunc.algEquivOfTranscendental_algebraMap, ← Polynomial.aeval_algebraMap_apply]
    rfl
  let τ := IsAlgClosure.equivOfEquiv Ω Ω (e.symm.trans (ρ.trans e))
  have key : ∀ g : Polynomial L, τ (Polynomial.aeval y g) = Polynomial.aeval y (g.map σ) := fun g => by
    rw [← he, IsAlgClosure.equivOfEquiv_algebraMap, RingEquiv.trans_apply, RingEquiv.symm_apply_apply,
      RingEquiv.trans_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap, he]
    rfl
  have hl : ∀ l, τ (algebraMap L Ω l) = algebraMap L Ω (σ l) := fun l => by simpa using key (.C l)
  exact ⟨.ofRingEquiv (f := τ) fun c => by rw [IsScalarTower.algebraMap_apply F L Ω, hl, σ.commutes],
    by simpa using key .X, hl⟩

theorem w243328 {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
    [IsScalarTower F E Ω] (h : Algebra.IsAlgebraic E Ω) {y : E} (hy : Algebra.IsAlgebraic F⟮y⟯ E) (z : Ω) :
    IsAlgebraic F⟮algebraMap E Ω y⟯ z :=
  w203229 (fun c => w532189 image_singleton.le (w068119 (IsScalarTower.toAlgHom F E Ω) (hy.1 c))) (h.1 z)

theorem w555328 {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (L : IntermediateField F Ω) {y z : Ω}
    (h : IsAlgebraic F⟮y⟯ z) : IsAlgebraic L⟮y⟯ z :=
  w193514 (fun c => w119619 (IntermediateField.algebraMap_mem _ (algebraMap F L c)))
    (fun _ hw => w119619 (subset_adjoin _ _ hw)) h

theorem w841743 : w140933 := by
  intro hG hI hO F E Ω _ _ _ _ _ _ _ _ hc ha
  let f := IsScalarTower.toAlgHom F E Ω
  let ρ := AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) (algebraicClosure F Ω)
  refine ⟨((adjoin F (range f)).fixingSubgroup.map ρ).index, fun y hy hE => ?_⟩
  have h1 : F⟮f y⟯ ≤ adjoin F (range f) := adjoin.mono F _ _ (by simp)
  have h2 : finrank F⟮y⟯ E = F⟮f y⟯.relfinrank (adjoin F (range f)) := by
    rw [← relfinrank_top_right, ← relfinrank_map_map _ _ f, adjoin_map, image_singleton, ← adjoin_univ, adjoin_map,
      image_univ]
  have h3 : Algebra.IsAlgebraic (algebraicClosure F Ω)⟮f y⟯ Ω := ⟨fun z => w555328 _ (w243328 ha hE z)⟩
  have h4 := hG F Ω ((algebraicClosure F Ω)⟮f y⟯.restrictScalars F)
    ((adjoin (algebraicClosure F Ω) (range f)).restrictScalars F)
    (adjoin.mono (algebraicClosure F Ω) {f y} (range f) (by simp)) h3
  conv_rhs at h4 => rw [restrictScalars_adjoin_eq_sup, restrictScalars_adjoin_eq_sup, fixingSubgroup_sup,
    fixingSubgroup_sup, ← restrictNormalHom_ker, inf_comm, inf_comm (MonoidHom.ker _)]
  rw [h2, hG F Ω _ _ h1 ⟨w243328 ha hE⟩, hI _ _ ρ _ _ (fixingSubgroup_le h1) (eq_top_iff.2 fun σ _ => ?_), ← h4]
  · rfl
  obtain ⟨τ, hτ, hl⟩ := hO F _ Ω hc (f y)
    ((transcendental_algebraMap_iff (algebraMap E Ω).injective).2 hy).algebraicClosure h3 σ
  refine ⟨τ, ?_, AlgEquiv.ext fun l => Subtype.ext ((τ.restrictNormal_commutes _ l).trans (hl l))⟩
  refine (IntermediateField.le_iff_le (Subgroup.zpowers τ) _).1 (adjoin_simple_le_iff.2 ?_) (Subgroup.mem_zpowers τ)
  rintro ⟨_, n, rfl⟩
  exact MulAction.fixedBy_subset_fixedBy_zpow Ω τ n hτ

end w439130.w034418.v610620
