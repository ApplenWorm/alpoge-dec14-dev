module
public import P.M93806
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial
open scoped TensorProduct

variable {g M : ℕ}

abbrev w466598.w496609 (P : w466598 g M) : Subalgebra ℤ P.v687809 :=
  Algebra.adjoin ℤ {Ideal.Quotient.mk P.v714870 (X (Sum.inr P.root))}

private theorem w755732 {A L L' : Type} [CommRing A] [Countable A] [Field L] [Field L']
    [IsAlgClosed L] [IsAlgClosed L'] [iL : Algebra A L] [w169375 : Algebra A L'] [fL : FaithfulSMul A L]
    [fL' : FaithfulSMul A L'] (hL : Cardinal.aleph0 < Cardinal.mk L) (w734074 : Cardinal.mk L = Cardinal.mk L') :
    Nonempty (L ≃ₐ[A] L') := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A L).isDomain _
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A L'
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    (Cardinal.mk_le_aleph0 (α := A)) hL
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    (Cardinal.mk_le_aleph0 (α := A)) (w734074 ▸ hL)
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.1 (h1.symm.trans (w734074.trans h2))
  let E : Algebra.adjoin A (Set.range ((↑) : s → L)) ≃ₐ[A] Algebra.adjoin A (Set.range ((↑) : t → L')) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv A e).trans ht.1.aevalEquiv)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv L L' E.toRingEquiv) fun a => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap L L' E.toRingEquiv (algebraMap A _ a)
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes] at h
  exact h

private theorem w780941 {R B C C' : Type*} [CommRing R] [CommRing B] [CommRing C]
    [CommRing C'] [Algebra R B] [iC : Algebra R C] [w680921 : Algebra R C'] (e : C ≃ₐ[R] C')
    [IsDomain (C' ⊗[R] B)] : IsDomain (C ⊗[R] B) :=
  (Algebra.TensorProduct.congr e AlgEquiv.refl).toMulEquiv.isDomain _

private theorem w387302 {ι : Type*} (s : Finset ι) (v : ι → w951984 g)
    (w573381 : ∀ i, v i ∈ w165526 g M) :
    ∃ d ∈ w407475 g M, d ≠ 0 ∧ ∀ i ∈ s, d * v i ∈ w407475 g M := by
  classical
  have w005232 : ∀ y ∈ Subring.closure (w407475 g M : Set (w951984 g)), y ∈ w407475 g M :=
    fun y hy => (Subring.closure_le (t := (w407475 g M).toSubring)).2 (fun x hx => hx) hy
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, w579870, hds⟩ := ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (w573381 a)
    by_cases w333658 : z = 0
    · refine ⟨d, hd, w579870, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, w333658, div_zero, mul_zero]; exact zero_mem _
      · exact hds i hi
    · refine ⟨d * z, mul_mem hd (w005232 z hz), mul_ne_zero w579870 w333658, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, mul_assoc, mul_div_cancel₀ _ w333658]; exact mul_mem hd (w005232 y hy)
      · rw [mul_comm d z, mul_assoc]; exact mul_mem (w005232 z hz) (hds i hi)

private theorem w962596 (w775088 : w703035 g M) {ι : Type} (v : ι → w951984 g)
    (w573381 : ∀ i, v i ∈ w165526 g M)
    (hli : LinearIndependent (IntermediateField.adjoin ℚ {w794249 M}) v) : LinearIndependent ℂ v := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  obtain ⟨d, -, w579870, hds⟩ := w387302 s v w573381
  have hF : ∀ i : s, ∃ F ∈ w666587 g M, algebraMap (w034115 g) (w951984 g) F = d * v i :=
    fun i => Subalgebra.mem_map.1 (hds i i.2)
  choose F w115941 w839783 using hF
  have hsum : ∀ (t : Finset s) (c : s → ℂ),
      algebraMap (w034115 g) (w951984 g) (∑ i ∈ t, c i • F i) = d * ∑ i ∈ t, c i • v i := by
    intro t c
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ (w034115 g) (w951984 g), w839783,
      Algebra.smul_def]
    ring
  have hK : LinearIndependent (IntermediateField.adjoin ℚ {w794249 M}) F := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have h1 := hsum t (fun j => (c j : ℂ))
    rw [show ∑ j ∈ t, (c j : ℂ) • F j = ∑ j ∈ t, c j • F j from rfl, hc, map_zero] at h1
    have h2 : ∑ j ∈ t, c j • (v ∘ Subtype.val) j = 0 :=
      (mul_eq_zero.1 h1.symm).resolve_left w579870
    exact linearIndependent_iff'.1 (hli.comp Subtype.val Subtype.val_injective) t c h2 i hi
  have hC := w775088 s F w115941 hK
  rw [linearIndependent_iff'] at hC ⊢
  intro t c hc i hi
  refine hC t c ?_ i hi
  apply IsFractionRing.injective (w034115 g) (w951984 g)
  rw [hsum, map_zero]
  simp only [Function.comp_apply] at hc
  rw [hc, mul_zero]


private theorem w325536 {A S H : Type} [CommRing A] [IsDomain A] [CommRing S]
    [Algebra A S] [Field H] [Algebra ℂ H] (ψ : A →+* ℂ) (w366857 : Function.Injective ψ) (ev : S →+* H)
    (w000881 : Function.Injective ev) (hψ : ∀ a, algebraMap ℂ H (ψ a) = ev (algebraMap A S a))
    (F : Subfield H) (hF : ∀ x, ev x ∈ F) (K' : IntermediateField ℚ ℂ)
    (hK' : ∀ c ∈ K', ∃ k : FractionRing A, IsFractionRing.lift w366857 k = c)
    (w036682 : ∀ {ι : Type} (v : ι → H), (∀ i, v i ∈ F) → LinearIndependent K' v → LinearIndependent ℂ v) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[A] S) := by
  let := ψ.toAlgebra
  let j := algebraMap ℂ H
  let : Algebra (FractionRing A) ℂ := (IsFractionRing.lift w366857).toAlgebra
  have : IsScalarTower A (FractionRing A) ℂ :=
    IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap w366857 a).symm
  let : Algebra (FractionRing A) H := (j.comp (algebraMap (FractionRing A) ℂ)).toAlgebra
  have : IsScalarTower (FractionRing A) ℂ H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra A H := (j.comp ψ).toAlgebra
  have : IsScalarTower A (FractionRing A) H := IsScalarTower.of_algebraMap_eq fun a => by
    change j (ψ a) = j (IsFractionRing.lift w366857 (algebraMap A (FractionRing A) a))
    rw [IsFractionRing.lift_algebraMap]
  let w588466 : S →ₐ[A] H := { ev with commutes' := fun a => (hψ a).symm }
  let β : FractionRing A ⊗[A] S →ₐ[FractionRing A] H :=
    Algebra.TensorProduct.lift (Algebra.ofId (FractionRing A) H) w588466 fun _ _ => Commute.all _ _
  have hβ : ∀ k x, β (k ⊗ₜ x) = j (IsFractionRing.lift w366857 k) * ev x := fun k x =>
    Algebra.TensorProduct.lift_tmul _ _ _ k x
  have w399197 : ∀ (c : A) (x : S),
      algebraMap A (FractionRing A) c • ((1 : FractionRing A) ⊗ₜ[A] x) = 1 ⊗ₜ (c • x) := by
    intro c x
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  have hden : ∀ z : FractionRing A ⊗[A] S, ∃ b : A, b ≠ 0 ∧
      ∃ x : S, algebraMap A (FractionRing A) b • z = 1 ⊗ₜ x := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors A) k
      refine ⟨b, nonZeroDivisors.coe_ne_zero b, a • x, ?_⟩
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, hab, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add z w hz hw =>
      obtain ⟨b, hb, x, hx⟩ := hz
      obtain ⟨b', hb', x', hx'⟩ := hw
      refine ⟨b * b', mul_ne_zero hb hb', b' • x + b • x', ?_⟩
      have e1 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • z =
          1 ⊗ₜ (b' • x) := by rw [mul_comm, mul_smul, hx, w399197]
      have e2 : (algebraMap A (FractionRing A) b * algebraMap A (FractionRing A) b') • w =
          1 ⊗ₜ (b • x') := by rw [mul_smul, hx', w399197]
      rw [map_mul, smul_add, e1, e2, TensorProduct.tmul_add]
  have w211779 : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, hb, x, hx⟩ := hden z
    have h1 : β (1 ⊗ₜ x) = 0 := by rw [← hx, map_smul, hz, smul_zero]
    rw [hβ, map_one, map_one, one_mul, ← map_zero ev] at h1
    rw [w000881 h1, TensorProduct.tmul_zero] at hx
    have hb' : algebraMap A (FractionRing A) b ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hb
    exact (smul_eq_zero.1 hx).resolve_left hb'
  have w408032 : ∀ z, β z ∈ F := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      rw [hβ]
      refine mul_mem ?_ (hF x)
      obtain ⟨a, b, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) k
      rw [IsFractionRing.lift_mk', map_div₀, hψ, hψ]
      exact div_mem (hF _) (hF _)
    | add z w hz hw => rw [map_add]; exact add_mem hz hw
  let b := Module.Basis.ofVectorSpace (FractionRing A) (FractionRing A ⊗[A] S)
  have w022724 : LinearIndependent (FractionRing A) fun i => β (b i) :=
    b.linearIndependent.map' β.toLinearMap (LinearMap.ker_eq_bot.2 w211779)
  have w382661 : LinearIndependent K' fun i => β (b i) := by
    rw [linearIndependent_iff'] at w022724 ⊢
    intro t c hc i hi
    choose k hk using fun i => hK' (c i) (c i).2
    have h := w022724 t k (by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      change j (IsFractionRing.lift w366857 (k i)) * _ = (c i : ℂ) • β (b i)
      rw [Algebra.smul_def, hk])
    have := hk i
    rw [h i hi, map_zero] at this
    exact Subtype.ext this.symm
  have hli := w036682 _ (fun i => w408032 (b i)) w382661
  let L := AlgHom.liftEquiv (FractionRing A) ℂ (FractionRing A ⊗[A] S) H β
  have hL : Function.Injective L := by
    classical
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨c, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight b).symm.surjective z
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at hz ⊢
    have hc : c = 0 := by
      apply linearIndependent_iff.1 hli
      rw [Finsupp.linearCombination_apply, ← hz, map_finsuppSum]
      refine Finsupp.sum_congr fun i _ => ?_
      rw [AlgHom.liftEquiv_tmul]
    simp [hc]
  have : IsDomain (ℂ ⊗[FractionRing A] (FractionRing A ⊗[A] S)) := Function.Injective.isDomain L hL
  exact (Algebra.TensorProduct.cancelBaseChange A (FractionRing A) (FractionRing A) ℂ S).symm.toMulEquiv.isDomain _

namespace w466598

variable (P : w466598 g M)

private abbrev w552838 : P.v687809 →ₐ[ℤ] w951984 g :=
  Ideal.kerLiftAlg (aeval P.w763552 : MvPolynomial P.v185394 ℤ →ₐ[ℤ] w951984 g)

private theorem w293634 : Function.Injective P.w552838 :=
  Ideal.kerLiftAlg_injective _

private theorem w306736 (G : MvPolynomial P.v185394 ℤ) :
    P.w552838 (Ideal.Quotient.mk P.v714870 G) = aeval P.w763552 G :=
  Ideal.kerLiftAlg_mk _ _

private theorem w043126 (x : P.v687809) : P.w552838 x ∈ w165526 g M := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [w306736]
  induction G using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul, aeval_X]
    refine mul_mem hp ?_
    rcases v with a | y
    · exact w860980 g M
        (Subalgebra.mem_map.2 ⟨_, w343485 M a, rfl⟩)
    · exact P.w859859 y

instance : P.v714870.IsPrime := RingHom.ker_isPrime (aeval P.w763552 : MvPolynomial P.v185394 ℤ →ₐ[ℤ] w951984 g)

private def w775934 : P.w496609 := ⟨Ideal.Quotient.mk P.v714870 (X (Sum.inr P.root)), Algebra.subset_adjoin rfl⟩

private theorem w640693 : P.w552838 (P.w775934 : P.v687809) = algebraMap ℂ (w951984 g) (w794249 M) := by
  rw [w775934, w306736, aeval_X]
  exact P.w139191

private theorem w342180 : ∃ N : ℕ, 0 < N ∧ w794249 M ^ N = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact ⟨1, one_pos, by simp [w794249]⟩
  · refine ⟨8 * M ^ 2, by positivity, ?_⟩
    have h := (Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)).pow_eq_one
    rw [w794249]
    push_cast at h
    exact h

private theorem w008781 : IsIntegral ℤ (P.w775934 : P.v687809) := by
  obtain ⟨N, hN, hζ⟩ := w342180 (M := M)
  have h : (P.w775934 : P.v687809) ^ N = 1 :=
    P.w293634 (by rw [map_pow, w640693, ← map_pow, hζ, map_one, map_one])
  refine ⟨Polynomial.X ^ N - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', ?_⟩
  simp [h]

private theorem w962836 : Algebra.IsIntegral ℤ P.w496609 :=
  Algebra.IsIntegral.adjoin fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact P.w008781

private theorem w516058 (φ : P.w496609 →+* ℂ) : Function.Injective φ := by
  have := P.w962836
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  obtain ⟨r, hr, c, hc⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha0)
  apply hr
  have h := congrArg φ hc
  rw [map_mul, ha, zero_mul, eq_intCast, map_intCast] at h
  exact_mod_cast h

private theorem w834533 : ∃ ψ : P.w496609 →+* ℂ,
    ∀ a, algebraMap ℂ (w951984 g) (ψ a) = P.w552838 (a : P.v687809) := by
  let j := algebraMap ℂ (w951984 g)
  have hj : Function.Injective j := j.injective
  have hmem : ∀ a : P.w496609, P.w552838 (a : P.v687809) ∈ j.range := by
    rintro ⟨a, ha⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨w794249 M, (P.w640693).symm⟩
    | algebraMap n => exact ⟨n, by simp⟩
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hj)
  refine ⟨e.symm.toRingHom.comp
    (((P.w552838 : P.v687809 →+* w951984 g).comp P.w496609.val.toRingHom).codRestrict j.range hmem),
    fun a => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [RingEquiv.ofLeftInverse_symm_apply]
  exact Function.invFun_eq (hmem a)


private theorem w098834 (w775088 : w703035 g M) (ψ : P.w496609 →+* ℂ)
    (hψ : ∀ a, algebraMap ℂ (w951984 g) (ψ a) = P.w552838 (a : P.v687809)) :
    letI := ψ.toAlgebra; IsDomain (ℂ ⊗[P.w496609] P.v687809) := by
  have w366857 : Function.Injective ψ := fun a b h =>
    Subtype.ext (P.w293634 (by rw [← hψ, ← hψ, h]))
  refine w325536 ψ w366857 (P.w552838 : P.v687809 →+* w951984 g) P.w293634
    hψ (w165526 g M) P.w043126 (IntermediateField.adjoin ℚ {w794249 M}) ?_
    (fun v w573381 hli => w962596 w775088 v w573381 hli)
  let E : IntermediateField ℚ ℂ :=
    Subfield.toIntermediateField (IsFractionRing.lift (K := FractionRing P.w496609) w366857).fieldRange
      fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
  have hζ : w794249 M ∈ E := by
    refine ⟨algebraMap P.w496609 (FractionRing P.w496609) P.w775934, ?_⟩
    rw [IsFractionRing.lift_algebraMap]
    apply (algebraMap ℂ (w951984 g)).injective
    rw [hψ, w640693]
  intro c hc
  exact IntermediateField.adjoin_simple_le_iff.2 hζ hc

end w466598

theorem w466598.w824319 (w775088 : w703035 g M) (P : w466598 g M)
    (φ : P.w496609 →+* ℂ) : letI := φ.toAlgebra; IsDomain (ℂ ⊗[P.w496609] P.v687809) := by
  obtain ⟨ψ, hψ⟩ := P.w834533
  have w592180 := P.w098834 w775088 ψ hψ
  have : Countable P.v687809 := Ideal.Quotient.mk_surjective.countable
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := w755732 (A := P.w496609) (L := ℂ) (L' := ℂ)
    (iL := φ.toAlgebra) (w169375 := ψ.toAlgebra)
    (fL := by let := φ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.w516058 φ))
    (fL' := by let := ψ.toAlgebra; exact (faithfulSMul_iff_algebraMap_injective _ _).2 (P.w516058 ψ))
    hc rfl
  exact w780941 (iC := φ.toAlgebra) (w680921 := ψ.toAlgebra) e

end w439130.w611278
