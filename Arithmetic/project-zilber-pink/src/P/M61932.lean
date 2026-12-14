import P.M45247
set_option autoImplicit false
noncomputable section
namespace w810138.w250134.w632775
open MvPolynomial

theorem w015263 (R S F : Type) [CommRing R] [CommRing S] [IsDomain S] [Field F] [IsAlgClosed F] (j : R →+* S)
    (φ : R →+* F) (hi : j.IsIntegral) (hj : Function.Injective j) (hφ : Function.Injective φ) :
    ∃ ψ : S →+* F, ψ.comp j = φ := by
  letI := j.toAlgebra
  letI := φ.toAlgebra
  haveI : IsDomain R := hj.isDomain j
  haveI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hj
  haveI : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective R F).2 hφ
  haveI : Algebra.IsIntegral R S := ⟨hi⟩
  exact ⟨(IsAlgClosed.lift : S →ₐ[R] F), RingHom.ext fun a => (IsAlgClosed.lift : S →ₐ[R] F).commutes a⟩

theorem ext : w745613 := by
  intro A B F _ _ _ _ j φ hi hk
  letI := j.toAlgebra
  haveI : Algebra.IsIntegral A B := ⟨hi⟩
  haveI := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) (⊥ : Ideal B) hk
  have e' : Q.comap j = RingHom.ker φ := e
  obtain ⟨ψ, hψ⟩ := w015263 (A ⧸ Q.comap j) (B ⧸ Q) F (Ideal.quotientMap Q j le_rfl)
    (Ideal.Quotient.lift _ φ fun a ha => e'.le ha) (RingHom.IsIntegral.quotient j hi) Ideal.quotientMap_injective
    (RingHom.lift_injective_of_ker_le_ideal _ _ e'.ge)
  exact ⟨ψ.comp (Ideal.Quotient.mk Q), RingHom.ext fun a => RingHom.congr_fun hψ (Ideal.Quotient.mk _ a)⟩

theorem v750528 : v019152 := by
  intro σ L _ _ _ _ T hT F _ _ _
  constructor
  · intro t
    let j₀ : MvPolynomial σ ℚ →+* L := (aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom
    have hX : ∀ i, j₀ (X i) = T i := fun i => aeval_X T i
    have hC : ∀ q : ℚ, j₀ (C q) = q := fun q => (aeval_C T q).trans (eq_ratCast _ q)
    have hm : ∀ f, j₀ f ∈ w377109 T := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C q => rw [hC]; exact w058158 T q
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | mul_X a i ha => rw [map_mul, hX]; exact mul_mem ha (w113124 T i)
    obtain ⟨ψ, hψ⟩ := ext _ _ F (j₀.codRestrict (w377109 T) hm) (aeval t : MvPolynomial σ ℚ →ₐ[ℚ] F).toRingHom
      (fun a => by
        obtain ⟨p, hp, h⟩ := (w912447 j₀).2 fun O hO =>
          w160371.1 a.2 O (fun i => hX i ▸ hO (X i)) fun q => hC q ▸ hO (C q)
        refine ⟨p, hp, Subtype.ext ?_⟩
        exact (Polynomial.hom_eval₂ p (j₀.codRestrict (w377109 T) hm) (w377109 T).subtype a).trans h)
      (fun f hf => by
        have h1 : j₀ f = j₀ 0 := by rw [map_zero]; exact congrArg Subtype.val hf
        rw [algebraicIndependent_iff_injective_aeval.1 hT.1 h1]
        exact zero_mem _)
    refine ⟨ψ, fun i => ?_⟩
    have e : (⟨T i, w113124 T i⟩ : w377109 T) = j₀.codRestrict (w377109 T) hm (X i) := Subtype.ext (hX i).symm
    rw [w273828 ψ (w113124 T i), e]
    exact (RingHom.congr_fun hψ (X i)).trans (aeval_X t i)
  · intro φ p x hp hc hx
    obtain ⟨q, hq, hd, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := (w377109 T).subtype)
      ((Polynomial.lifts_iff_coeff_lifts p).2 fun k => ⟨⟨_, hc k⟩, rfl⟩) hp
    have hs : q.Splits := Polynomial.Splits.of_splits_map_of_injective (i := (w377109 T).subtype) Subtype.val_injective
      (IsAlgClosed.splits _) fun a ha => by
        rw [hq] at ha
        exact ⟨⟨a, w691011 hp hc (Polynomial.isRoot_of_mem_roots ha)⟩, rfl⟩
    have h1 : Polynomial.eval₂RingHom φ x q = 0 := by
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, hd, ← hx]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hq, Polynomial.coeff_map]
      exact congrArg (· * x ^ k) (v013988 φ _).symm
    rw [hs.eq_prod_roots_of_monic hm, map_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at h1
    obtain ⟨a, ha, e⟩ := Multiset.mem_map.1 h1
    refine ⟨a, a.2, ?_, ?_⟩
    · rw [← hq]
      exact (Polynomial.isRoot_of_mem_roots ha).map (f := (w377109 T).subtype)
    · rw [v013988]
      have e1 : x - φ a = 0 := by simpa using e
      exact (sub_eq_zero.1 e1).symm

theorem w316758 (K L D : Type) [Field K] [CharZero K] [Field L] [CommRing D] (f : K →+* D) (g : D →+* L)
    (hg : Function.Surjective g) (hn : IsNilpotent (RingHom.ker g))
    (halg : ∀ a : L, ∃ p : Polynomial K, p ≠ 0 ∧ p.eval₂ (g.comp f) a = 0) :
    ∃ s : L →+* D, (∀ a, g (s a) = a) ∧ ∀ k, s (g (f k)) = f k := by
  letI := f.toAlgebra
  letI := (g.comp f).toAlgebra
  haveI : Algebra.IsAlgebraic K L := ⟨halg⟩
  haveI := Algebra.FormallyEtale.of_isSeparable K L
  let g' : D →ₐ[K] L := ⟨g, fun _ => rfl⟩
  exact ⟨(Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K L) g' hg hn : L →ₐ[K] D),
    fun a => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K L) g' hg hn a,
    fun k => (Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K L) g' hg hn).commutes k⟩

theorem w066388 : w192061 := by
  intro σ L _ _ _ _ T hT w
  let g : TrivSqZeroExt L L →+* L := (TrivSqZeroExt.fstHom L L L).toRingHom
  let f₀ : MvPolynomial σ ℚ →+* TrivSqZeroExt L L :=
    eval₂Hom ((TrivSqZeroExt.inlHom L L).comp (algebraMap ℚ L)) fun i => ⟨T i, w i⟩
  have hX : ∀ i, f₀ (X i) = ⟨T i, w i⟩ := fun i => eval₂Hom_X' _ _ i
  have h0 : ∀ r, g (f₀ r) = aeval T r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C q => rw [aeval_C]; exact congrArg g (eval₂Hom_C _ _ q)
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | mul_X a i ha => rw [map_mul, map_mul, map_mul, ha, hX, aeval_X]; rfl
  have hu : ∀ y : nonZeroDivisors (MvPolynomial σ ℚ), IsUnit (f₀ y) := fun y =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (Ne.isUnit fun h => nonZeroDivisors.coe_ne_zero y
      (algebraicIndependent_iff_injective_aeval.1 hT.1 (by rw [← h0, map_zero]; exact h)))
  let K := FractionRing (MvPolynomial σ ℚ)
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial σ ℚ) K)
  have hf : ∀ r, (IsLocalization.lift hu : K →+* _) (algebraMap _ K r) = f₀ r := IsLocalization.lift_eq hu
  obtain ⟨s, h1, h2⟩ := w316758 K L _ (IsLocalization.lift hu) g (fun a => ⟨⟨a, 0⟩, rfl⟩)
    ⟨2, by
      rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      intro a ha b hb
      have ha' : a.fst = 0 := ha
      have hb' : b.fst = 0 := hb
      exact TrivSqZeroExt.ext (by simp [ha']) (by simp [ha', hb'])⟩
    fun a => by
      obtain ⟨p, hp, h⟩ := hT.isAlgebraic.isAlgebraic a
      have hi : Function.Injective ((algebraMap (MvPolynomial σ ℚ) K).comp
          hT.1.aevalEquiv.symm.toRingEquiv.toRingHom) := fun _ _ e =>
        hT.1.aevalEquiv.symm.injective (IsFractionRing.injective (MvPolynomial σ ℚ) K e)
      refine ⟨_, (Polynomial.map_ne_zero_iff hi).2 hp, ?_⟩
      rw [Polynomial.eval₂_map, ← h, Polynomial.aeval_def]
      congr 1
      refine RingHom.ext fun x => ?_
      exact ((congrArg g (hf _)).trans (h0 _)).trans
        ((hT.1.algebraMap_aevalEquiv _).symm.trans (congrArg _ (hT.1.aevalEquiv.apply_symm_apply x)))
  have w860464 : ∀ a, (s a).fst = a := h1
  refine ⟨Derivation.mk' (AddMonoidHom.mk' (fun a => (s a).snd) fun a b => by simp).toIntLinearMap fun a b => ?_,
    fun i => ?_⟩
  · change (s (a * b)).snd = a * (s b).snd + b * (s a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, w860464, w860464, mul_comm b]
    rfl
  · have := h2 (algebraMap _ K (X i : MvPolynomial σ ℚ))
    rw [hf, h0, aeval_X, hX] at this
    exact congrArg TrivSqZeroExt.snd this

theorem v418731 : w053640 := by
  classical
  intro K L κ _ _ _ _ _ _ _ x
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let E := IntermediateField.adjoin K (Set.range x)
  haveI : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  let y : κ → E := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let ℓ : (E →ₐ[K] L) × (E →ₐ[K] L) → MvPolynomial κ L := fun p => ∑ i, C (p.1 (y i) - p.2 (y i)) * X i
  have hℓ : ∀ p (c : κ → L), eval c (ℓ p) = ∑ i, (p.1 (y i) - p.2 (y i)) * c i := fun p c => by simp [ℓ]
  have hP : ∏ p ∈ (Finset.univ : Finset (E →ₐ[K] L)).offDiag, ℓ p ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp h => (Finset.mem_offDiag.1 hp).2.2 ?_
    refine IntermediateField.adjoin_algHom_ext K ?_
    rintro _ ⟨i, rfl⟩
    have := hℓ p (Pi.single i 1)
    rw [h, map_zero, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same, mul_one] at this
    exact sub_eq_zero.1 this.symm
  have hd : (∏ p ∈ (Finset.univ : Finset (E →ₐ[K] L)).offDiag, ℓ p).totalDegree ≤ Module.finrank K E ^ 2 := by
    refine (totalDegree_finset_prod _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun p _ => ?_).trans ?_)
    · refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ => (totalDegree_mul _ _).trans ?_)
      rw [totalDegree_C, totalDegree_X]
    · rw [Finset.offDiag_card, Finset.card_univ, AlgHom.card, smul_eq_mul, mul_one, sq]
      exact Nat.sub_le _ _
  by_contra hc
  refine hP (eq_zero_of_eval_zero_at_prod_finset _
    (fun _ => (Finset.range (Module.finrank K E ^ 2 + 1)).image (Nat.cast : ℕ → L)) (fun i => ?_) fun z hz => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ i).trans hd)
  choose c hc' e using fun i => Finset.mem_image.1 (hz i)
  by_contra h0
  refine hc ⟨c, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc' i)), ?_⟩
  have h1 := (Field.primitive_element_iff_algHom_eq_of_eval' K L (fun _ => IsAlgClosed.splits _)
    (∑ i, (c i : E) * y i)).2 fun φ ψ h => by
      by_contra w713276
      rw [map_prod] at h0
      refine h0 (Finset.prod_eq_zero (i := (φ, ψ))
        (Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, w713276⟩) ?_)
      simp only [map_sum, map_mul, map_natCast] at h
      rw [hℓ, ← sub_eq_zero.2 h, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← e i]; ring
  have h2 := congrArg IntermediateField.lift h1
  rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] at h2
  have e1 : ((∑ i, (c i : E) * y i : E) : L) = ∑ i, (c i : L) * x i := by
    refine (map_sum E.val _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, map_natCast]
    rfl
  rw [← e1]
  exact h2

theorem all : w745613 ∧ v019152 ∧ w192061 ∧ w053640 := ⟨ext, v750528, w066388, v418731⟩
end w810138.w250134.w632775
