module
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import Mathlib.RingTheory.Etale.Field

@[expose] public section

namespace w439130.w056416

open TensorProduct

theorem w376708 {B : Type*} [CommRing B] [IsArtinianRing B]
    [IsReduced B] {a b : B} (hab : a * b = 0) :
    ∃ e : B, IsIdempotentElem e ∧ e * a = 0 ∧ (1 - e) * b = 0 := by
  classical
  let φ := IsArtinianRing.equivPi B
  refine ⟨φ.symm fun m ↦ if a ∈ m.asIdeal then 1 else 0, ?_, ?_, ?_⟩
  · apply φ.injective
    ext m
    simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply]
    split_ifs <;> simp
  · apply φ.injective
    ext m
    simp only [map_mul, AlgEquiv.apply_symm_apply, Pi.mul_apply, map_zero, Pi.zero_apply]
    split_ifs with h
    · simp [φ, Ideal.Quotient.eq_zero_iff_mem.mpr h]
    · simp
  · apply φ.injective
    ext m
    simp only [map_mul, map_sub, map_one, AlgEquiv.apply_symm_apply, Pi.mul_apply,
      Pi.sub_apply, Pi.one_apply, map_zero, Pi.zero_apply]
    split_ifs with h
    · simp
    · have hb : b ∈ m.asIdeal :=
        (m.isMaximal.isPrime.mem_or_mem (hab ▸ m.asIdeal.zero_mem)).resolve_left h
      simp [φ, Ideal.Quotient.eq_zero_iff_mem.mpr hb]

theorem w975759 {A : Type*} [CommRing A]
    (H : ∀ a b : A, a * b = 0 → ∃ e : A, e * a = 0 ∧ (1 - e) * b = 0)
    (q : Ideal A) [q.IsPrime] : IsDomain (Localization.AtPrime q) := by
  have key : ∀ a b : A, a * b = 0 →
      (∃ m : q.primeCompl, (m : A) * a = 0) ∨ ∃ m : q.primeCompl, (m : A) * b = 0 := by
    intro a b hab
    obtain ⟨e, w284325, w758808⟩ := H a b hab
    by_cases he : e ∈ q
    · refine Or.inr ⟨⟨1 - e, fun h ↦ ?_⟩, w758808⟩
      exact ‹q.IsPrime›.ne_top ((Ideal.eq_top_iff_one q).mpr (by simpa using q.add_mem h he))
    · exact Or.inl ⟨⟨e, he⟩, w284325⟩
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {x y} hxy ↦ ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl y
  rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at hxy
  obtain ⟨u, hu⟩ := hxy
  rcases key (u * a) b (by rw [mul_assoc]; exact hu) with ⟨m, hm⟩ | ⟨m, hm⟩
  · left
    exact (IsLocalization.mk'_eq_zero_iff a s).mpr ⟨m * u, by rw [Submonoid.coe_mul, mul_assoc, hm]⟩
  · right
    exact (IsLocalization.mk'_eq_zero_iff b t).mpr ⟨m, hm⟩

theorem w660768 {P A : Type*} [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [CommRing A] [Algebra P A] [Algebra.Etale P A] (q : Ideal A) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) := by
  refine w975759 (fun a b hab ↦ ?_) q
  let K := FractionRing P
  have hinj : Function.Injective (Algebra.TensorProduct.includeLeft : A →ₐ[A] A ⊗[P] K) :=
    Algebra.TensorProduct.includeLeft_injective (IsFractionRing.injective P K)
  have : IsReduced (K ⊗[P] A) := Algebra.FormallyUnramified.isReduced_of_field K _
  have : Module.Finite K (K ⊗[P] A) := Algebra.FormallyUnramified.finite_of_free K _
  have : IsArtinianRing (K ⊗[P] A) := IsArtinianRing.of_finite K _
  let c := Algebra.TensorProduct.comm P K A
  obtain ⟨e, he, w284325, w758808⟩ := w376708
    (a := (1 : K) ⊗ₜ[P] a) (b := (1 : K) ⊗ₜ[P] b)
    (by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hab, TensorProduct.tmul_zero])
  have w681963 : IsIdempotentElem (c e) := he.map c
  have hint : IsIntegral A (c e) := by
    refine ⟨Polynomial.X * (Polynomial.X - Polynomial.C 1),
      Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1), ?_⟩
    simp [mul_sub, w681963.eq]
  obtain ⟨t, ht⟩ :=
    (TensorProduct.toIntegralClosure_bijective_of_smooth (R := P) (S := A) (B := K)).2 ⟨c e, hint⟩
  have hmem : ∀ t : A ⊗[P] integralClosure P K, ∃ x : A,
      x ⊗ₜ[P] (1 : K) = (TensorProduct.toIntegralClosure P A K t : A ⊗[P] K) := by
    intro t
    induction t with
    | tmul x y =>
      obtain ⟨p, hp⟩ : (y : K) ∈ (⊥ : Subalgebra P K) := by
        rw [← IsIntegrallyClosed.integralClosure_eq_bot P K]; exact y.2
      refine ⟨p • x, ?_⟩
      simp [TensorProduct.toIntegralClosure, ← hp, TensorProduct.smul_tmul,
        Algebra.algebraMap_eq_smul_one]
    | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, w573381⟩ := hy
      exact ⟨u + v, by simp [TensorProduct.add_tmul, hu, w573381]⟩
  obtain ⟨x, hx⟩ := hmem t
  rw [ht] at hx
  change x ⊗ₜ[P] (1 : K) = c e at hx
  have hca : ∀ z : A, c ((1 : K) ⊗ₜ[P] z) = z ⊗ₜ[P] (1 : K) := fun z ↦ rfl
  refine ⟨x, hinj ?_, hinj ?_⟩
  · have := congrArg c w284325
    rw [map_mul, hca, ← hx, map_zero] at this
    simpa [Algebra.TensorProduct.tmul_mul_tmul] using this
  · have := congrArg c w758808
    rw [map_mul, map_sub, map_one, hca, ← hx, map_zero] at this
    rw [map_mul, map_sub, map_one, map_zero]
    simpa using this

theorem w008796 {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (q : Ideal A) [q.IsPrime] : IsDomain (Localization.AtPrime q) := by
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := q)
  have hd : Disjoint (Submonoid.powers f : Set A) q :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hf
  let q' := q.map (algebraMap A (Localization.Away f))
  have : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) _ _ ‹_› hd
  have : IsDomain (Localization.AtPrime q') :=
    w660768 (P := MvPolynomial (Fin n) k) q'
  have hc : q'.comap (algebraMap A (Localization.Away f)) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers f) _ ‹_› hd
  have : IsLocalization q.primeCompl (Localization.AtPrime q') := by
    have h : IsLocalization.AtPrime (Localization.AtPrime q')
        (q'.comap (algebraMap A (Localization.Away f))) := inferInstance
    convert h using 2
    exact hc.symm
  exact MulEquiv.isDomain _
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (Localization.AtPrime q')).toMulEquiv

end w439130.w056416
