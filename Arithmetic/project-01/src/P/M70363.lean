module
public import P.M99738
public import Mathlib.RingTheory.Etale.Locus

@[expose] public section

namespace w729997

private theorem w908326 {P S κ : Type*} [CommRing P] [CommRing S] [Algebra P S]
    (v : κ → S) (w573381 : Ideal.span (Set.range v) = ⊤)
    (h : ∀ l, Algebra.Etale P (Localization.Away (v l))) : Algebra.Etale P S := by
  have : Algebra.FinitePresentation P S :=
    Algebra.FinitePresentation.of_span_eq_top_target _ w573381 <| by
      rintro _ ⟨l, rfl⟩
      exact (h l).finitePresentation
  refine ⟨?_, this⟩
  rw [← Algebra.etaleLocus_eq_univ_iff, ← Set.univ_subset_iff, ← TopologicalSpace.Opens.coe_top,
    ← PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mpr w573381]
  simp only [TopologicalSpace.Opens.coe_iSup, Set.iUnion_subset_iff,
    Algebra.basicOpen_subset_etaleLocus_iff]
  rintro _ ⟨l, rfl⟩
  exact (h l).formallyEtale

private theorem w118605 {P S κ : Type*} [CommRing P] [CommRing S] [Algebra P S]
    (v : κ → S) (w573381 : Ideal.span (Set.range v) = ⊤)
    (h : ∀ l, Algebra.Smooth P (Localization.Away (v l))) : Algebra.Smooth P S := by
  have : Algebra.FinitePresentation P S :=
    Algebra.FinitePresentation.of_span_eq_top_target _ w573381 <| by
      rintro _ ⟨l, rfl⟩
      exact (h l).finitePresentation
  refine ⟨?_, this⟩
  rw [← Algebra.smoothLocus_eq_univ_iff, ← Set.univ_subset_iff, ← TopologicalSpace.Opens.coe_top,
    ← PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mpr w573381]
  simp only [TopologicalSpace.Opens.coe_iSup, Set.iUnion_subset_iff,
    Algebra.basicOpen_subset_smoothLocus_iff]
  rintro _ ⟨l, rfl⟩
  exact (h l).formallySmooth

private theorem w845187 {R κ : Type*} [CommRing R] (u : κ → R) (t : R)
    (ht : t ∈ (Ideal.span (Set.range u)).radical) :
    Ideal.span (Set.range fun l ↦ algebraMap R (Localization.Away t) (u l)) = ⊤ := by
  obtain ⟨n, hn⟩ := ht
  apply Ideal.eq_top_of_isUnit_mem _ _ ((IsLocalization.Away.algebraMap_isUnit t).pow n)
  rw [← map_pow, Set.range_comp' (algebraMap R (Localization.Away t)) u, ← Ideal.map_span]
  exact Ideal.mem_map_of_mem _ hn

private noncomputable def w266163 {P R : Type*} [CommRing P] [CommRing R] [Algebra P R]
    (u t : R) :
    Localization.Away (algebraMap R (Localization.Away u) t) ≃ₐ[P]
      Localization.Away (algebraMap R (Localization.Away t) u) :=
  (IsLocalization.algEquiv (Submonoid.powers (t * u)) _ _).restrictScalars P

private theorem w911111 {P R κ : Type*} [CommRing P] [CommRing R] [Algebra P R]
    (u : κ → R) (t : R) (ht : t ∈ (Ideal.span (Set.range u)).radical)
    (h : ∀ l, Algebra.Etale P (Localization.Away (u l))) :
    Algebra.Etale P (Localization.Away t) := by
  refine w908326 _ (w845187 u t ht) fun l ↦ ?_
  have : Algebra.Etale (Localization.Away (u l))
      (Localization.Away (algebraMap R (Localization.Away (u l)) t)) :=
    .of_isLocalizationAway (algebraMap R _ t)
  have : Algebra.Etale P (Localization.Away (algebraMap R (Localization.Away (u l)) t)) :=
    Algebra.Etale.comp P (Localization.Away (u l)) _
  exact Algebra.Etale.of_equiv (w266163 (P := P) (u l) t)

theorem w289776 {A R κ : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (u : κ → R) (t : R) (ht : t ∈ (Ideal.span (Set.range u)).radical)
    (h : ∀ l, Algebra.Smooth A (Localization.Away (u l))) :
    Algebra.Smooth A (Localization.Away t) := by
  refine w118605 _ (w845187 u t ht) fun l ↦ ?_
  have : Algebra.Smooth (Localization.Away (u l))
      (Localization.Away (algebraMap R (Localization.Away (u l)) t)) :=
    ⟨Algebra.FormallySmooth.of_isLocalization
      (.powers (algebraMap R (Localization.Away (u l)) t)),
      IsLocalization.Away.finitePresentation (algebraMap R (Localization.Away (u l)) t)⟩
  have : Algebra.Smooth A (Localization.Away (algebraMap R (Localization.Away (u l)) t)) :=
    Algebra.Smooth.comp A (Localization.Away (u l)) _
  exact Algebra.Smooth.of_equiv (w266163 (P := A) (u l) t)

theorem w804999 {A R ι κ : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (x : ι → R) (u : κ → R) (t : R) (ht : t ∈ (Ideal.span (Set.range u)).radical)
    (h : ∀ l, (MvPolynomial.aeval (fun i ↦ algebraMap R (Localization.Away (u l)) (x i)) :
      MvPolynomial ι A →ₐ[A] Localization.Away (u l)).toRingHom.Etale) :
    (MvPolynomial.aeval (fun i ↦ algebraMap R (Localization.Away t) (x i)) :
      MvPolynomial ι A →ₐ[A] Localization.Away t).toRingHom.Etale := by
  let : Algebra (MvPolynomial ι A) R := (MvPolynomial.aeval x).toRingHom.toAlgebra
  have key (r : R) :
      (MvPolynomial.aeval (fun i ↦ algebraMap R (Localization.Away r) (x i)) :
        MvPolynomial ι A →ₐ[A] Localization.Away r).toRingHom =
        algebraMap (MvPolynomial ι A) (Localization.Away r) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial ι A) R (Localization.Away r)]
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
    · intro i
      simp [RingHom.algebraMap_toAlgebra]
  rw [key, RingHom.etale_algebraMap]
  refine w911111 u t ht fun l ↦ ?_
  rw [← RingHom.etale_algebraMap, ← key]
  exact h l

theorem w383047 {R B C σ : Type*} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C] (t : R)
    [IsLocalization.Away t B] (x : σ → C)
    (h : (MvPolynomial.aeval x : MvPolynomial σ R →ₐ[R] C).toRingHom.Etale) :
    (MvPolynomial.aeval x : MvPolynomial σ B →ₐ[B] C).toRingHom.Etale := by
  let := MvPolynomial.algebraMvPolynomial (σ := σ) (R := R) (S := B)
  let : Algebra (MvPolynomial σ R) C :=
    (MvPolynomial.aeval x : MvPolynomial σ R →ₐ[R] C).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial σ R) C := h
  have : IsLocalization.Away (MvPolynomial.C t : MvPolynomial σ R) (MvPolynomial σ B) := by
    have := MvPolynomial.isLocalization (σ := σ) (Submonoid.powers t) B
    rwa [Submonoid.map_powers] at this
  have : Algebra.Etale (MvPolynomial σ R) (MvPolynomial σ B) :=
    .of_isLocalizationAway (MvPolynomial.C t)
  let : Algebra (MvPolynomial σ B) C :=
    (MvPolynomial.aeval x : MvPolynomial σ B →ₐ[B] C).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial σ R) (MvPolynomial σ B) C := by
    refine IsScalarTower.of_algebraMap_eq' (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_)
    · simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
    · simp [RingHom.algebraMap_toAlgebra]
  exact Algebra.Etale.of_restrictScalars (MvPolynomial σ R) _ _

private theorem w979761 {R B C σ : Type*} [CommRing R] [CommRing B]
    [CommRing C] [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C] (t : R)
    [IsLocalization.Away t B] (x : σ → C)
    (h : (MvPolynomial.aeval x : MvPolynomial σ B →ₐ[B] C).toRingHom.Etale) :
    (MvPolynomial.aeval x : MvPolynomial σ R →ₐ[R] C).toRingHom.Etale := by
  let := MvPolynomial.algebraMvPolynomial (σ := σ) (R := R) (S := B)
  have : IsLocalization.Away (MvPolynomial.C t : MvPolynomial σ R) (MvPolynomial σ B) := by
    have := MvPolynomial.isLocalization (σ := σ) (Submonoid.powers t) B
    rwa [Submonoid.map_powers] at this
  have : Algebra.Etale (MvPolynomial σ R) (MvPolynomial σ B) :=
    .of_isLocalizationAway (MvPolynomial.C t)
  let : Algebra (MvPolynomial σ B) C :=
    (MvPolynomial.aeval x : MvPolynomial σ B →ₐ[B] C).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial σ B) C := h
  let : Algebra (MvPolynomial σ R) C :=
    (MvPolynomial.aeval x : MvPolynomial σ R →ₐ[R] C).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial σ R) (MvPolynomial σ B) C := by
    refine IsScalarTower.of_algebraMap_eq' (MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_)
    · simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
    · simp [RingHom.algebraMap_toAlgebra]
  exact Algebra.Etale.comp (MvPolynomial σ R) (MvPolynomial σ B) C

private theorem w299574 {R Φ : Type*} [CommRing R] (W : Φ → R) (t u : R)
    (ht : t ∈ (Ideal.span (Set.range W)).radical) :
    t * u ∈ (Ideal.span (Set.range fun l ↦ W l * u)).radical := by
  obtain ⟨n, hn⟩ := ht
  refine ⟨n + 1, ?_⟩
  have : t ^ n * u ∈ Ideal.span (Set.range fun l ↦ W l * u) := by
    have := Ideal.mul_mem_mul hn (Ideal.mem_span_singleton_self u)
    rwa [Ideal.span_mul_span, Set.mul_singleton, ← Set.range_comp] at this
  rw [show (t * u) ^ (n + 1) = t ^ n * u * (t * u ^ n) by ring]
  exact Ideal.mul_mem_right _ _ this

theorem w332965 {A R C ι σ Φ : Type*} [CommRing A] [CommRing R] [CommRing C]
    [Algebra A R] [Algebra A C] [Algebra R C] [IsScalarTower A R C]
    (t : R) (W : Φ → R) (ht : t ∈ (Ideal.span (Set.range W)).radical) (f : Φ → ι → R)
    (u : C) (x : σ → C)
    (hR : ∀ l, (MvPolynomial.aeval (fun i ↦ algebraMap R (Localization.Away (W l)) (f l i)) :
      MvPolynomial ι A →ₐ[A] Localization.Away (W l)).toRingHom.Etale)
    (hC : ∀ l, (MvPolynomial.aeval
      (fun i ↦ algebraMap C (Localization.Away (algebraMap R C (W l) * u))
        (Sum.elim (fun i ↦ algebraMap R C (f l i)) x i)) :
      MvPolynomial (ι ⊕ σ) A →ₐ[A] Localization.Away (algebraMap R C (W l) * u)).toRingHom.Etale) :
    (MvPolynomial.aeval
      (fun i ↦ algebraMap C (Localization.Away (algebraMap R C t * u)) (x i)) :
      MvPolynomial σ R →ₐ[R] Localization.Away (algebraMap R C t * u)).toRingHom.Etale := by
  refine w804999 x (fun l ↦ algebraMap R C (W l) * u) _
    (w299574 _ _ u ?_) fun l ↦ ?_
  · obtain ⟨n, hn⟩ := ht
    refine ⟨n, ?_⟩
    rw [← map_pow, Set.range_comp' (algebraMap R C) W, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hn
  set w056596 := Localization.Away (algebraMap R C (W l) * u)
  have hW : IsUnit (algebraMap R w056596 (W l)) := by
    rw [IsScalarTower.algebraMap_apply R C w056596]
    exact IsLocalization.Away.isUnit_of_dvd (x := algebraMap R C (W l) * u) (dvd_mul_right _ _)
  let : Algebra (Localization.Away (W l)) w056596 := (IsLocalization.Away.lift (W l) hW).toAlgebra
  have hlift : (algebraMap (Localization.Away (W l)) w056596).comp
      (algebraMap R (Localization.Away (W l))) = algebraMap R w056596 :=
    IsLocalization.Away.lift_comp (W l) hW
  have : IsScalarTower R (Localization.Away (W l)) w056596 := IsScalarTower.of_algebraMap_eq' hlift.symm
  have : IsScalarTower A (Localization.Away (W l)) w056596 := IsScalarTower.of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq A R (Localization.Away (W l)), ← RingHom.comp_assoc, hlift,
      ← IsScalarTower.algebraMap_eq]
  refine w979761 (W l) _ <|
    w941212 (k := A) (fun i ↦ algebraMap R (Localization.Away (W l)) (f l i))
      _ (hR l) ?_
  have e : Sum.elim (fun i ↦ algebraMap (Localization.Away (W l)) w056596
      (algebraMap R (Localization.Away (W l)) (f l i))) (fun i ↦ algebraMap C w056596 (x i)) =
      fun i ↦ algebraMap C w056596 (Sum.elim (fun i ↦ algebraMap R C (f l i)) x i) := by
    funext i
    rcases i with i | i
    · simp [← IsScalarTower.algebraMap_apply]
    · rfl
  rw [e]
  exact hC l

end w729997
