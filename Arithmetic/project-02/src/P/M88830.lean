import P.M82706
noncomputable section
namespace w439130.w893729.w052580.w429407
open KaehlerDifferential

lemma w506083 (X Y K : Type) [CommRing X] [CommRing Y] [CommRing K] [Algebra X Y] [Algebra Y K]
    [Algebra X K] [IsScalarTower X Y K] [Algebra.FormallyUnramified X Y] :
    Function.Bijective (KaehlerDifferential.map X Y K K) := by
  refine ⟨?_, KaehlerDifferential.map_surjective X Y K⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map X Y K x).mp hx
  rw [Subsingleton.elim z 0, map_zero]

lemma v779947 (k K : Type) [Field k] [Field K] [Algebra k K] (t : K)
    (h : Function.Bijective fun s : K => s • D k K t) : Module.finrank K Ω[K⁄k] = 1 := by
  let e : K ≃ₗ[K] Ω[K⁄k] := LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (D k K t)) h
  rw [← e.finrank_eq, Module.finrank_self]

lemma w978710 (A E K : Type) [CommRing A] [IsDomain A] [Field E] [Field K] [Algebra A E] [IsFractionRing A E]
    [Algebra E K] [Algebra A K] [IsScalarTower A E K] (h : Module.finrank K Ω[K⁄E] = 1) :
    Module.finrank K Ω[K⁄A] = 1 := by
  have : Algebra.FormallyEtale A E := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  rw [(LinearEquiv.ofBijective _ (w506083 A E K)).finrank_eq, h]

lemma w403561 (A S K : Type) [CommRing A] [CommRing S] [IsLocalRing S] [IsDomain S] [Field K]
    [Algebra A S] [Algebra S K] [Algebra A K] [IsScalarTower A S K] [IsFractionRing S K]
    [Algebra.FormallySmooth A S] [Module.Finite S Ω[S⁄A]] (h : Module.finrank K Ω[K⁄A] = 1) :
    ∃ ω : Ω[S⁄A], ∀ x, ∃ c : S, x = c • ω := by
  have : Module.Free S Ω[S⁄A] := Module.free_of_flat_of_isLocalRing
  have : Algebra.FormallyEtale S K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  have : FaithfulSMul S K := (faithfulSMul_iff_algebraMap_injective S K).mpr (IsFractionRing.injective S K)
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale A S K
  have h1 : Module.finrank S Ω[S⁄A] = 1 := hb.finrank_eq.symm.trans h
  let b := Module.finBasisOfFinrankEq S Ω[S⁄A] h1
  refine ⟨b 0, fun x => ⟨b.repr x 0, ?_⟩⟩
  conv_lhs => rw [← b.sum_repr x]
  simp

lemma v232785 (A S k : Type) [CommRing A] [CommRing S] [CommRing k] [Algebra A S] [Algebra S k] [Algebra A k]
    [IsScalarTower A S k] (ω : Ω[S⁄A]) (hω : ∀ x, ∃ c : S, x = c • ω) (d d' : Derivation A S k) (u f : S) :
    d u * d' f = d f * d' u := by
  obtain ⟨a, ha⟩ := hω (D A S u)
  obtain ⟨b, hb⟩ := hω (D A S f)
  rw [← d.liftKaehlerDifferential_comp_D, ← d'.liftKaehlerDifferential_comp_D,
    ← d.liftKaehlerDifferential_comp_D f, ← d'.liftKaehlerDifferential_comp_D u, ha, hb]
  simp only [map_smul, Algebra.smul_def]
  ring

lemma v973109 (A B S k : Type) [CommRing A] [CommRing B] [CommRing S] [CommRing k] [Algebra A B] [Algebra B S]
    [Algebra A S] [IsScalarTower A B S] [Algebra.FormallyEtale B S] [Algebra S k] [Algebra B k] [Algebra A k]
    [IsScalarTower B S k] [IsScalarTower A B k] [IsScalarTower A S k] (d : Derivation A B k) :
    ∃ D : Derivation A S k, ∀ b, D (algebraMap B S b) = d b := by
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale A B S
  refine ⟨(hb.lift d.liftKaehlerDifferential).compDer (KaehlerDifferential.D A S), fun b => ?_⟩
  show (hb.lift d.liftKaehlerDifferential) (D A S (algebraMap B S b)) = d b
  rw [← KaehlerDifferential.map_D A A B S, hb.lift_eq, d.liftKaehlerDifferential_comp_D]

example (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [h : Algebra.IsStandardSmoothOfRelativeDimension 1 R S] :
    Algebra.FormallySmooth R S := by
  have := h.isStandardSmooth
  infer_instance

end w439130.w893729.w052580.w429407
