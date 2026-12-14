import P.M58238

noncomputable section

namespace w439130.w285463.v861911



section w168511

open Polynomial IntermediateField Module

variable {F E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]

theorem w740196
    (hE : ∀ x : E, IsIntegral F x → x ∈ (algebraMap F E).range)
    {θ : Ω} (hθ : IsIntegral F θ) :
    (minpoly E θ).natDegree = (minpoly F θ).natDegree := by
  have hd := minpoly.dvd_map_of_isScalarTower F E θ
  have hg : (minpoly E θ).Monic := minpoly.monic hθ.tower_top
  have hl := integralClosure.mem_lifts_of_monic_of_dvd_map E (minpoly.monic hθ) hg hd
  obtain ⟨p, hp⟩ : ∃ p : F[X], p.map (algebraMap F E) = minpoly E θ := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    rw [lifts_iff_coeff_lifts] at hl
    intro n
    obtain ⟨c, hc⟩ := hl n
    have hci : IsIntegral F ((minpoly E θ).coeff n) := by
      rw [← hc]; exact c.2
    obtain ⟨y, hy⟩ := RingHom.mem_range.mp (hE _ hci)
    exact ⟨y, hy⟩
  apply le_antisymm
  · exact (natDegree_le_of_dvd hd ((minpoly.monic hθ).map _).ne_zero).trans natDegree_map_le
  · have hp0 : p ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero] at hp
      exact hg.ne_zero hp.symm
    have hdvd : minpoly F θ ∣ p := minpoly.dvd F θ (by
      rw [← aeval_map_algebraMap E, hp, minpoly.aeval])
    calc (minpoly F θ).natDegree ≤ p.natDegree := natDegree_le_of_dvd hdvd hp0
      _ = (minpoly E θ).natDegree := by rw [← hp, natDegree_map]

theorem w738902 [CharZero F]
    (hE : ∀ x : E, IsIntegral F x → x ∈ (algebraMap F E).range)
    {S : Set Ω} (hS : S.Finite) (hi : ∀ x ∈ S, IsIntegral F x) :
    finrank E (adjoin E S) = finrank F (adjoin F S) := by
  have : Finite S := hS.to_subtype
  have : FiniteDimensional F (adjoin F S) := finiteDimensional_adjoin hi
  obtain ⟨θ, w254123, hθ⟩ : ∃ θ ∈ adjoin F S, F⟮θ⟯ = adjoin F S := by
    obtain ⟨α, hα⟩ := Field.exists_primitive_element F (adjoin F S)
    exact ⟨α, α.2, by simpa only [lift_adjoin_simple, lift_top] using congr_arg lift hα⟩
  have w368208 : IsIntegral F θ :=
    (Algebra.IsIntegral.isIntegral (R := F) (⟨θ, w254123⟩ : adjoin F S)).map (adjoin F S).val
  have w695223 : adjoin E S = E⟮θ⟯ := by
    apply le_antisymm
    · refine adjoin_le_iff.2 fun s hs => ?_
      have hs' : s ∈ F⟮θ⟯ := by rw [hθ]; exact subset_adjoin F S hs
      have hle : F⟮θ⟯ ≤ IntermediateField.restrictScalars F E⟮θ⟯ :=
        adjoin_simple_le_iff.2 (mem_adjoin_simple_self E θ)
      exact hle hs'
    · refine adjoin_simple_le_iff.2 ?_
      have hle : adjoin F S ≤ IntermediateField.restrictScalars F (adjoin E S) :=
        adjoin_le_iff.2 fun x hx => subset_adjoin E S hx
      exact hle w254123
  rw [w695223, adjoin.finrank w368208.tower_top, w740196 hE w368208,
    ← adjoin.finrank w368208, hθ]

end w168511

theorem w986753 : w082243 := by
  intro _ K Ω _ _ _ _ M M' r b hle w005232 hb htop f hf
  letI : Algebra M M' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower M M' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero M := (algebraMap M Ω).charZero
  have hE : ∀ x : M', IsIntegral M x → x ∈ (algebraMap M M').range := by
    intro x hx
    have hx' : IsIntegral M (x : Ω) := hx.map (IsScalarTower.toAlgHom M M' Ω)
    exact RingHom.mem_range.mpr ⟨⟨x, w005232 x x.2 hx'.isAlgebraic⟩, rfl⟩
  have hS1 : (Set.range b).Finite := Set.finite_range b
  have hS2 : (insert f (Set.range b)).Finite := hS1.insert f
  have hi1 : ∀ x ∈ Set.range b, IsIntegral M x := by
    rintro _ ⟨i, rfl⟩; exact (hb i).isIntegral
  have w264240 : ∀ x ∈ insert f (Set.range b), IsIntegral M x := by
    rintro x (rfl | hx)
    · exact hf.isIntegral
    · exact hi1 x hx
  have w841570 : IntermediateField.adjoin M' (insert f (Set.range b)) = ⊤ :=
    eq_top_iff.2 (htop ▸ IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _))
  have hrank : Module.finrank M (IntermediateField.adjoin M (Set.range b)) =
      Module.finrank M (IntermediateField.adjoin M (insert f (Set.range b))) := by
    rw [← w738902 hE hS1 hi1,
      ← w738902 hE hS2 w264240, htop, w841570]
  have : Finite (insert f (Set.range b) : Set Ω) := hS2.to_subtype
  have : FiniteDimensional M (IntermediateField.adjoin M (insert f (Set.range b))) :=
    IntermediateField.finiteDimensional_adjoin w264240
  have heq := IntermediateField.eq_of_le_of_finrank_eq
    (IntermediateField.adjoin.mono M _ _ (Set.subset_insert f (Set.range b))) hrank
  have w524057 : f ∈ IntermediateField.adjoin M (Set.range b) :=
    heq ▸ IntermediateField.subset_adjoin M _ (Set.mem_insert f _)
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup]
  exact w524057

end w439130.w285463.v861911
