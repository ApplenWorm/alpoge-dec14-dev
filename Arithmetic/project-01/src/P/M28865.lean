module
public import P.M18776
public import P.M88567
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

namespace w729997

variable {k C ι : Type*} [Field k] [CharZero k] [CommRing C] [IsDomain C] [Algebra k C]
  [DecidableEq ι]

omit [CharZero k] [IsDomain C] in
private theorem w218534 (x : ι → C) (E : ι → Derivation k C C)
    (hE : ∀ i j, E i (x j) = if i = j then 1 else 0) (i : ι) (p : MvPolynomial ι k) :
    E i (MvPolynomial.aeval x p) = MvPolynomial.aeval x (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, hp, MvPolynomial.aeval_X, hE,
      MvPolynomial.pderiv_X]
    by_cases h : i = j
    · subst h
      simp
    · simp [h, Ne.symm h]

theorem w572333 (x : ι → C) (E : ι → Derivation k C C)
    (hE : ∀ i j, E i (x j) = if i = j then 1 else 0) : AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff_injective_aeval]
  refine (RingHom.injective_iff_ker_eq_bot (MvPolynomial.aeval (R := k) x).toRingHom).mpr ?_
  by_contra w713276
  have hstab : ∀ i, ∀ p ∈ RingHom.ker (MvPolynomial.aeval (R := k) x).toRingHom,
      MvPolynomial.pderiv i p ∈ RingHom.ker (MvPolynomial.aeval (R := k) x).toRingHom := by
    intro i p hp
    rw [RingHom.mem_ker] at hp ⊢
    change MvPolynomial.aeval x (MvPolynomial.pderiv i p) = 0
    rw [← w218534 x E hE]
    change MvPolynomial.aeval x p = 0 at hp
    rw [hp, map_zero]
  have h1 := (Ideal.eq_top_iff_one _).mp (w627929 _ hstab w713276)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

theorem w283324 [Finite ι] [Algebra.FiniteType k C]
    (x : ι → C) (E : ι → Derivation k C C)
    (hE : ∀ i j, E i (x j) = if i = j then 1 else 0)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) C) :
    (MvPolynomial.aeval x : MvPolynomial ι k →ₐ[k] C).toRingHom.Etale := by
  have hx := w572333 x E hE
  let : Algebra (MvPolynomial ι k) C := (MvPolynomial.aeval x).toRingHom.toAlgebra
  have w428092 : ∀ p, algebraMap (MvPolynomial ι k) C p = MvPolynomial.aeval x p := fun _ ↦ rfl
  have : IsScalarTower k (MvPolynomial ι k) C := .of_algebraMap_eq fun r ↦ by
    rw [w428092, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  change Algebra.Etale (MvPolynomial ι k) C
  have hinj : Function.Injective (algebraMap (MvPolynomial ι k) C) :=
    (algebraicIndependent_iff_injective_aeval.mp hx)
  have : Algebra.IsAlgebraic (MvPolynomial ι k) C :=
    Algebra.IsAlgebraic.ringHom_of_comp_eq hx.aevalEquiv.symm (RingHom.id C)
      hx.aevalEquiv.symm.injective Function.surjective_id
      (RingHom.ext fun a ↦ hx.aeval_repr a)
  have : Algebra.FiniteType (MvPolynomial ι k) C :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ C
  have : Algebra.FinitePresentation (MvPolynomial ι k) C :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : FaithfulSMul (MvPolynomial ι k) (FractionRing C) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (by
      rw [IsScalarTower.algebraMap_eq _ C (FractionRing C)]
      exact (IsFractionRing.injective C (FractionRing C)).comp hinj)
  let : Algebra (FractionRing (MvPolynomial ι k)) (FractionRing C) :=
    FractionRing.liftAlgebra _ (FractionRing C)
  have : Algebra.IsAlgebraic (MvPolynomial ι k) (FractionRing C) :=
    (IsFractionRing.isAlgebraic_iff' _ C (FractionRing C)).1 inferInstance
  have : Algebra.IsAlgebraic (FractionRing (MvPolynomial ι k)) (FractionRing C) :=
    ⟨fun c ↦ (IsFractionRing.isAlgebraic_iff (MvPolynomial ι k) (FractionRing (MvPolynomial ι k))
      (FractionRing C)).1 (Algebra.IsAlgebraic.isAlgebraic c)⟩
  have : CharZero (FractionRing (MvPolynomial ι k)) :=
    charZero_of_injective_algebraMap (algebraMap k (FractionRing (MvPolynomial ι k))).injective
  have : Algebra.FormallyEtale (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) :=
    .of_isLocalization (nonZeroDivisors _)
  have : Algebra.FormallyEtale (FractionRing (MvPolynomial ι k)) (FractionRing C) :=
    .of_isSeparable _ _
  have : Algebra.FormallyEtale (MvPolynomial ι k) (FractionRing C) :=
    .comp _ (FractionRing (MvPolynomial ι k)) _
  have w203611 : ∀ i p, E i (algebraMap (MvPolynomial ι k) C p) =
      algebraMap (MvPolynomial ι k) C (MvPolynomial.pderiv i p) :=
    w218534 x E hE
  have : Algebra.Smooth (MvPolynomial ι k) C := by
    refine w523010 (k := k) (fun i ↦ MvPolynomial.pderiv i) E w203611
      (nonZeroDivisors C) (FractionRing C) fun J w513829 ⟨t, ht, htJ⟩ ↦ ?_
    have w713276 : J.under (MvPolynomial ι k) ≠ ⊥ :=
      Ideal.under_ne_bot_of_algebraic_mem (nonZeroDivisors.ne_zero ht) htJ
        (Algebra.IsAlgebraic.isAlgebraic t)
    have hstab : ∀ i, ∀ p ∈ J.under (MvPolynomial ι k),
        MvPolynomial.pderiv i p ∈ J.under (MvPolynomial ι k) := by
      intro i p hp
      rw [Ideal.mem_under] at hp ⊢
      rw [← w203611]
      exact w513829 i _ hp
    have h1 := (Ideal.eq_top_iff_one _).mp (w627929 _ hstab w713276)
    rw [Ideal.mem_under, map_one] at h1
    exact (Ideal.eq_top_iff_one _).mpr h1
  have : Algebra.FormallyUnramified (MvPolynomial ι k) C := by
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    suffices h : ∀ ω : Ω[C⁄MvPolynomial ι k], ω = 0 by rw [h a, h b]
    intro ω
    have : Module.Projective C Ω[C⁄MvPolynomial ι k] :=
      Algebra.FormallySmooth.projective_kaehlerDifferential
    obtain ⟨s, hs⟩ := this.out
    have : Module.IsTorsionFree C Ω[C⁄MvPolynomial ι k] :=
      Function.Injective.moduleIsTorsionFree s hs.injective (map_smul s)
    have hω : KaehlerDifferential.map (MvPolynomial ι k) (MvPolynomial ι k) C (FractionRing C) ω
        = 0 := Subsingleton.elim _ _
    obtain ⟨⟨c, hc⟩, w826260⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors C)
      (KaehlerDifferential.map (MvPolynomial ι k) (MvPolynomial ι k) C (FractionRing C))).mp hω
    exact (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero hc)).mp w826260
  exact Algebra.Etale.iff_formallyUnramified_and_smooth.mpr ⟨inferInstance, inferInstance⟩

end w729997
