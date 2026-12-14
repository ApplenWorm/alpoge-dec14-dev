import Mathlib

set_option autoImplicit false
noncomputable section
namespace w258468.w301416
open MvPolynomial Set

variable {k K σ : Type} [Field k] [Field K] [Algebra k K]

theorem w466488 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (P : MvPolynomial σ A) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem w265577 {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} (i : Function.Injective f) (P : MvPolynomial σ A) :
    (map f P).totalDegree = P.totalDegree := by
  rw [totalDegree, support_map_of_injective P i, totalDegree]

theorem v791575 {P : MvPolynomial σ k} : IsUnit P ↔ P ≠ 0 ∧ P.totalDegree = 0 := by
  refine ⟨fun h => ⟨h.ne_zero, (isUnit_iff_totalDegree_of_isReduced.1 h).2⟩, fun ⟨p, q⟩ => ?_⟩
  rw [totalDegree_eq_zero_iff_eq_C] at q
  rw [q] at p ⊢
  exact (Ne.isUnit fun z => p (by rw [z, map_zero])).map C

theorem w043446 (P : MvPolynomial σ k) : IsUnit (map (algebraMap k K) P) ↔ IsUnit P := by
  rw [v791575, v791575, w265577 (algebraMap k K).injective, map_ne_zero_iff _ (map_injective _ (algebraMap k K).injective)]

theorem w908861 [IsAlgClosed k] (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] [Algebra.FiniteType k R] : Nonempty (R →ₐ[k] k) := by
  obtain ⟨m, _⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  exact ⟨(IsAlgClosed.lift : _ →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)⟩

theorem w646030 [IsAlgClosed k] (S : Finset K) : Nonempty (Algebra.adjoin k (S : Set K) →ₐ[k] k) :=
  have : Algebra.FiniteType k (Algebra.adjoin k (S : Set K)) := (Subalgebra.fg_iff_finiteType _).1 ⟨S, rfl⟩
  w908861 _

theorem w403806 [IsAlgClosed k] (P : MvPolynomial σ k) : Irreducible (map (algebraMap k K) P) ↔ Irreducible P := by
  classical
  refine ⟨fun h => ⟨mt (w043446 P).2 h.1, fun a b e => (h.2 (e ▸ map_mul _ a b)).imp (w043446 a).1 (w043446 b).1⟩,
    fun h => ⟨mt (w043446 P).1 h.1, fun A B e => ?_⟩⟩
  obtain ⟨φ⟩ := w646030 (k := k) (A.coeffs ∪ B.coeffs)
  have l (Q : MvPolynomial σ K) (q : Q.coeffs ⊆ A.coeffs ∪ B.coeffs) :
      Q ∈ range (map (algebraMap (Algebra.adjoin k ((A.coeffs ∪ B.coeffs : Finset K) : Set K)) K)) :=
    mem_range_map_iff_coeffs_subset.2 fun x m => ⟨⟨x, Algebra.subset_adjoin (q m)⟩, rfl⟩
  obtain ⟨a, ha⟩ := l A Finset.subset_union_left
  obtain ⟨b, hb⟩ := l B Finset.subset_union_right
  generalize Algebra.adjoin k ((A.coeffs ∪ B.coeffs : Finset K) : Set K) = R at φ a b ha hb
  subst ha hb
  have i : Function.Injective (algebraMap R K) := Subtype.val_injective
  have e1 : map (algebraMap k R) P = a * b := map_injective _ i (by rw [map_map, map_mul]; exact e)
  have e2 : P = map φ.toRingHom a * map φ.toRingHom b := by
    rw [← map_mul, ← e1, map_map, show φ.toRingHom.comp (algebraMap k R) = .id k from φ.comp_algebraMap, map_id]
  have n := mul_ne_zero_iff.1 (e ▸ (map_ne_zero_iff _ (map_injective _ (algebraMap k K).injective)).2 h.ne_zero)
  have n' := mul_ne_zero_iff.1 (e2 ▸ h.ne_zero)
  have d1 := totalDegree_mul_of_isDomain n.1 n.2
  have d2 := totalDegree_mul_of_isDomain n'.1 n'.2
  rw [← e, w265577 (algebraMap k K).injective] at d1
  rw [← e2] at d2
  have d3 := (w466488 φ.toRingHom a).trans_eq (w265577 i a).symm
  have w485701 := (w466488 φ.toRingHom b).trans_eq (w265577 i b).symm
  exact (h.2 e2).imp (fun u => v791575.2 ⟨n.1, by have := (v791575.1 u).2; omega⟩) fun u => v791575.2 ⟨n.2, by have := (v791575.1 u).2; omega⟩

theorem w317477 {D : Type} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] {g : D →+* K} (i : Function.Injective g) {t : K}
    {R A : Polynomial D} (p : Irreducible R) (h : R.eval₂ g t = 0) (a : A.eval₂ g t = 0) : R ∣ A := by
  obtain ⟨_, c⟩ : ∃ _ : Algebra (FractionRing D) K, (algebraMap (FractionRing D) K).comp (algebraMap D _) = g :=
    ⟨(IsFractionRing.lift i).toAlgebra, RingHom.ext fun x => IsFractionRing.lift_algebraMap i x⟩
  have q := p.isPrimitive fun d => by
    rw [Polynomial.eq_C_of_natDegree_eq_zero d, Polynomial.eval₂_C, map_eq_zero_iff _ i] at h
    exact p.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero d, h, map_zero])
  rw [← c, ← Polynomial.eval₂_map, ← Polynomial.aeval_def] at h a
  exact q.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing D) ((Dvd.intro _
    (minpoly.eq_of_irreducible ((q.irreducible_iff_irreducible_map_fraction_map (K := FractionRing D)).1 p) h)).trans (minpoly.dvd _ t a))

theorem gen {η : Option σ → K} (i : AlgebraicIndependent k (η ∘ some)) {χ A : MvPolynomial (Option σ) k} (p : Irreducible χ)
    (h : aeval η χ = 0) (a : aeval η A = 0) : χ ∣ A := by
  have e (Q : MvPolynomial (Option σ) k) : (optionEquivLeft k σ Q).eval₂ (aeval (η ∘ some) : MvPolynomial σ k →ₐ[k] K) (η none) = aeval η Q :=
    DFunLike.congr_fun (algHom_ext (f := (Polynomial.aevalTower (aeval (η ∘ some)) (η none)).comp (optionEquivLeft k σ).toAlgHom)
      fun o => by cases o <;> simp) Q
  have inj : Function.Injective ((aeval (η ∘ some) : MvPolynomial σ k →ₐ[k] K) : MvPolynomial σ k →+* K) := fun _ _ z => i z
  exact (map_dvd_iff (optionEquivLeft k σ)).1 (w317477 inj ((MulEquiv.irreducible_iff (optionEquivLeft k σ)).2 p) ((e χ).trans h) ((e A).trans a))

end w258468.w301416
