module
public import P.M91011

@[expose] public section

namespace w439130.V.w159965

open Module TrivSqZeroExt

theorem w383939 {K : Type} [Field K] [CharZero K] {ι : Type} {x : ι → K}
    (hx : IsTranscendenceBasis ℚ x) (v : ι → K) : ∃ D : Derivation ℚ K K, ∀ i, D (x i) = v i := by
  classical
  let w118748 : (MvPolynomial ι ℚ) →ₐ[ℚ] TrivSqZeroExt K K := MvPolynomial.aeval fun i => inl (x i) + inr (v i)
  have h0 : (fstHom ℚ K K).comp w118748 = MvPolynomial.aeval x :=
    MvPolynomial.algHom_ext fun i => by simp [w118748]
  have w918091 : ∀ p, (w118748 p).fst = MvPolynomial.aeval x p := fun p => by
    rw [← h0]; rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial ι ℚ), IsUnit (w118748 y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, w918091, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hx.1 (by rw [h, map_zero]))
  let σ1 : FractionRing (MvPolynomial ι ℚ) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι ℚ)) (g := w118748.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) p) = w118748 p :=
    fun p => IsLocalization.lift_eq _ _
  let : Algebra ℚ (FractionRing (MvPolynomial ι ℚ)) := OreLocalization.instAlgebra
  let e : FractionRing (MvPolynomial ι ℚ) ≃+* IntermediateField.adjoin ℚ (Set.range x) :=
    hx.1.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) p) : K) =
      MvPolynomial.aeval x p := hx.1.aevalEquivField_algebraMap_apply_coe
  let L := IntermediateField.adjoin ℚ (Set.range x)
  let w653596 : L →+* TrivSqZeroExt K K := σ1.comp e.symm.toRingHom
  have hfst : ∀ l : L, (w653596 l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (fstHom ℚ K K).toRingHom.comp σ1 =
        L.val.toRingHom.comp e.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι ℚ)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [hσ1, w918091, he]
    show (σ1 (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have hx' : ∀ i, w653596 ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ = inl (x i) + inr (v i) := by
    intro i
    have : e.symm ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ =
        algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ)) (MvPolynomial.X i) := by
      rw [RingEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [he, MvPolynomial.aeval_X]
    show σ1 (e.symm _) = _
    rw [this, hσ1]
    simp [w118748]
  have : Algebra.IsAlgebraic L K := hx.isAlgebraic_field
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := w653596.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (fstHom ℚ K K).toRingHom with commutes' := fun l => hfst l }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have w441061 : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let σ : K →ₐ[L] TrivSqZeroExt K K := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ w441061
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ w441061 y
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toRatLinearMap fun a b => ?_, fun i => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · show (σ (x i)).snd = v i
    have h : σ (x i) = w653596 ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :=
      σ.commutes ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
    rw [h, hx']
    simp

theorem w084953 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (b : Basis (Fin n) K (Derivation ℚ K K)) (s : Fin (n + 1) → K) : ¬ AlgebraicIndependent ℚ s := by
  intro hs
  classical
  obtain ⟨T, w941848, hT⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range s) hs.to_subtype_range
  choose D hD using fun j : Fin (n + 1) =>
    w383939 hT fun t : T => if (t : K) = s j then (1 : K) else 0
  have hDs : ∀ j l, D j (s l) = if l = j then 1 else 0 := by
    intro j l
    rw [show s l = ((⟨s l, w941848 ⟨l, rfl⟩⟩ : T) : K) from rfl, hD j, hs.injective.eq_iff]
    congr
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun E => Derivation.coeFnAddMonoidHom E (s i)) hg
    simp only [map_sum, Finset.sum_apply, map_zero, Pi.zero_apply,
      Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, hDs, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    exact h
  have := Module.Finite.of_basis b
  have h := hli.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b] at h
  simp at h

end w439130.V.w159965
