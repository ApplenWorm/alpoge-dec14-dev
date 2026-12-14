import P.M94421

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open w285463 w285463.v861911 w285463.v296206

open Polynomial in
theorem w723135 (_ : w210300) : w478512.v301065 := by
  intro K Ω _ _ _ _ δ x hx
  have tr : Transcendental K x := fun a => hx (by
    have := congrArg δ (minpoly.aeval K x)
    rw [Derivation.map_aeval, map_zero, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left
      ((minpoly.irreducible a.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K x)))
  refine ⟨tr, fun s hs => ?_⟩
  let L : IntermediateField K Ω := (adjoin K⟮x⟯ (s : Set Ω)).restrictScalars K
  have fin : FiniteDimensional K⟮x⟯ (adjoin K⟮x⟯ (s : Set Ω)) :=
    finiteDimensional_adjoin fun z hz => (hs z hz).isIntegral
  let t : L := ⟨x, (adjoin K⟮x⟯ (s : Set Ω)).algebraMap_mem (AdjoinSimple.gen K x)⟩
  have tt : Transcendental K t := (transcendental_algebraMap_iff (algebraMap L Ω).injective).1 tr
  have e0 : K⟮t⟯.map L.val = K⟮x⟯ := by rw [adjoin_map]; simp [t]
  have f2 : FiniteDimensional K⟮t⟯ L := Module.Finite.of_equiv_equiv (A₁ := K⟮x⟯) (B₁ := adjoin K⟮x⟯ (s : Set Ω))
    ((K⟮t⟯.equivMap L.val).trans (equivOfEq e0)).symm.toRingEquiv (RingEquiv.refl _) (by
      ext a
      obtain ⟨a, rfl⟩ := ((K⟮t⟯.equivMap L.val).trans (equivOfEq e0)).surjective a
      exact congrArg (fun z : K⟮t⟯ => ((z : L) : Ω)) (AlgEquiv.symm_apply_apply _ a))
  have bij := (w519636.w572472 K L ⟨t, tt, f2⟩).2.2 t ⟨tt, inferInstance⟩
  let ε := LinearEquiv.ofBijective (LinearMap.toSpanSingleton L _ (D K L t)) bij
  refine ⟨L, ε.symm.toLinearMap.compDer (D K L), ⟨t, tt, f2⟩, subset_adjoin K⟮x⟯ _, fun z => ?_⟩
  have := congrArg (δ.compAlgebraMap L).liftKaehlerDifferential (ε.apply_symm_apply (D K L z))
  rw [show ∀ c, ε c = c • D K L t from fun _ => rfl, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at this
  exact this.symm.trans (mul_comm _ _)

end w439130.v240138.w478512
