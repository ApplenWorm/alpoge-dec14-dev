import P.M05259
import P.M28784

namespace w439130.w705092.Cone

open Polynomial

private theorem w495387 {A B M : Type*} [CommRing A]
    [CommRing B] [IsDomain B] [Field M] [IsAlgClosed M] [Algebra A B] [Algebra.IsIntegral A B]
    (hinj : Function.Injective (algebraMap A B)) (ρ₀ : A →+* M) :
    ∃ ρ : B →+* M, ρ.comp (algebraMap A B) = ρ₀ := by
  classical
  set P := RingHom.ker ρ₀
  have : P.IsPrime := RingHom.ker_isPrime ρ₀
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  have : Q.IsPrime := hQ
  have : Q.LiesOver P := ⟨hQP.symm⟩
  let : Algebra (A ⧸ P) M := ρ₀.kerLift.toAlgebra
  have : Module.IsTorsionFree (A ⧸ P) M :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (RingHom.kerLift_injective ρ₀)
  have : Module.IsTorsionFree (A ⧸ P) (B ⧸ Q) :=
    Module.isTorsionFree_iff_faithfulSMul.mpr inferInstance
  let σ : (B ⧸ Q) →ₐ[A ⧸ P] M := IsAlgClosed.lift
  refine ⟨σ.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have h1 : Ideal.Quotient.mk Q (algebraMap A B a) =
      algebraMap (A ⧸ P) (B ⧸ Q) (Ideal.Quotient.mk P a) :=
    (Ideal.Quotient.algebraMap_mk_of_liesOver Q P a).symm
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, σ.commutes]
  exact RingHom.kerLift_mk ρ₀ a

theorem w085274 : w072757 := by
  intro K L _ _ _ _ _ _ T₀ T
  classical
  let S : Finset K := T₀ ∪ T.biUnion fun t => (minpoly K t).support.image (minpoly K t).coeff
  let R₀ : Subalgebra ℚ K := Algebra.adjoin ℚ (S : Set K)
  let g : R₀ →+* L := (algebraMap K L).comp (R₀.val : R₀ →+* K)
  have hg : Function.Injective g := (algebraMap K L).injective.comp Subtype.val_injective
  have w775088 : ∀ r : ℚ, algebraMap ℚ L r = g (algebraMap ℚ R₀ r) := fun r => by
    change _ = algebraMap K L (algebraMap ℚ K r)
    rw [eq_ratCast (algebraMap ℚ L), eq_ratCast (algebraMap ℚ K), map_ratCast]
  let R : Subalgebra ℚ L :=
    { carrier := {y | g.IsIntegralElem y}
      mul_mem' := fun hx hy => RingHom.IsIntegralElem.mul g hx hy
      add_mem' := fun hx hy => RingHom.IsIntegralElem.add g hx hy
      algebraMap_mem' := fun r => by
        simp only [Set.mem_ofPred_eq, w775088 r]
        exact g.isIntegralElem_map }
  let j : R₀ →+* R := g.codRestrict R fun _ => g.isIntegralElem_map
  have hj : Function.Injective j := fun a b h => hg (congrArg Subtype.val h)
  refine ⟨R₀, R, j, Subalgebra.fg_adjoin_finset S, ?_, ?_, fun _ => rfl, ?_⟩
  · intro x hx
    exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _ hx))
  · intro t ht
    have hint : IsIntegral K t := (Algebra.IsAlgebraic.isAlgebraic t).isIntegral
    have hlift : (minpoly K t).map (algebraMap K L) ∈ lifts g := by
      rw [lifts_iff_coeff_lifts]
      intro n
      rw [coeff_map]
      by_cases hn : (minpoly K t).coeff n = 0
      · exact ⟨0, by rw [hn, map_zero, map_zero]⟩
      · have hS : (minpoly K t).coeff n ∈ S :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨t, ht, Finset.mem_image.mpr ⟨n, mem_support_iff.mpr hn, rfl⟩⟩)
        exact ⟨⟨_, Algebra.subset_adjoin (Finset.mem_coe.mpr hS)⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift ((minpoly.monic hint).map _)
    refine ⟨q, hqm, ?_⟩
    rw [← eval_map, hq, eval_map, ← aeval_def, minpoly.aeval]
  · intro M _ _ ρ₀
    let : Algebra R₀ R := j.toAlgebra
    have : Algebra.IsIntegral R₀ R := ⟨fun y => by
      obtain ⟨p, w527694, hp⟩ := y.2
      refine ⟨p, w527694, Subtype.val_injective ?_⟩
      have h := hom_eval₂ p j (R.val : R →+* L) y
      have hc : (R.val : R →+* L).comp j = g := rfl
      rw [hc] at h
      change (R.val : R →+* L) (eval₂ j y p) = (R.val : R →+* L) 0
      rw [h, map_zero]
      exact hp⟩
    exact w495387 hj ρ₀

end w439130.w705092.Cone
