module
public import P.M57192
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

@[expose] public section

open TensorProduct

namespace w729997

universe w

private theorem w668245 {R S σ : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : MvPolynomial (Option σ) R) :
    MvPolynomial.optionEquivLeft S σ (MvPolynomial.map f p) =
      (MvPolynomial.optionEquivLeft R σ p).map (MvPolynomial.map f) := by
  have h : (MvPolynomial.optionEquivLeft S σ).toRingHom.comp (MvPolynomial.map f) =
      (Polynomial.mapRingHom (MvPolynomial.map f)).comp
        (MvPolynomial.optionEquivLeft R σ).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [MvPolynomial.optionEquivLeft_C]
    · cases i <;> simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.optionEquivLeft_X_some]
  exact congrArg (fun φ : MvPolynomial (Option σ) R →+* Polynomial (MvPolynomial σ S) => φ p) h

private noncomputable def w821417 {A σ : Type*} (K : Type*) [CommRing A] [CommRing K]
    [Algebra A K] (F : Polynomial (MvPolynomial σ A)) :
    K ⊗[A] AdjoinRoot F ≃+* AdjoinRoot (F.map (MvPolynomial.map (algebraMap A K))) :=
  (AdjoinRoot.tensorAlgEquiv (T := K) F
      (F.map (Algebra.TensorProduct.includeRight : MvPolynomial σ A →ₐ[A] K ⊗[A] _).toRingHom)
      rfl).toRingEquiv.trans
    (AdjoinRoot.mapRingEquiv (MvPolynomial.algebraTensorAlgEquiv A K).toRingEquiv _ _
      (Associated.of_eq (by
        rw [Polynomial.map_map]
        congr 1
        refine RingHom.ext fun p => ?_
        change MvPolynomial.algebraTensorAlgEquiv A K ((1 : K) ⊗ₜ[A] p) = _
        simp)))

private theorem w137820 {A σ : Type*} (K : Type*) [CommRing A]
    [CommRing K] [Algebra A K] (F : Polynomial (MvPolynomial σ A)) (g : MvPolynomial σ A) :
    w821417 K F ((1 : K) ⊗ₜ[A] AdjoinRoot.of F g) =
      AdjoinRoot.of _ (MvPolynomial.map (algebraMap A K) g) := by
  simp only [w821417, RingEquiv.trans_apply,
    AlgEquiv.coe_ringEquiv, AdjoinRoot.tensorAlgEquiv_of, AdjoinRoot.coe_mapRingEquiv,
    AdjoinRoot.map_of]
  simp

theorem w420068 {A σ : Type*} (Ω : Type*) [CommRing A]
    [Finite σ] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω]
    (F : Polynomial (MvPolynomial σ A)) (hF : F.Monic) [IsDomain (Ω ⊗[A] AdjoinRoot F)]
    {g : MvPolynomial σ A} (hg : g ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      IsDomain (k ⊗[A] AdjoinRoot F) ∧ (1 : k) ⊗ₜ[A] AdjoinRoot.of F g ≠ 0 := by
  have hinj := FaithfulSMul.algebraMap_injective A Ω
  set w421768 := F.map (MvPolynomial.map (algebraMap A Ω))
  have : IsDomain (AdjoinRoot w421768) := (w821417 Ω F).toMulEquiv.symm.isDomain _
  have w287420 : w421768 ≠ 0 := (hF.map _).ne_zero
  have hprime : Prime w421768 :=
    (Ideal.span_singleton_prime w287420).mp (Ideal.Quotient.isDomain_iff_prime _ |>.mp ‹_›)
  set G := (MvPolynomial.optionEquivLeft A σ).symm F with hG
  have w927910 : MvPolynomial.optionEquivLeft A σ G = F := by simp [hG]
  have hirr : Irreducible (MvPolynomial.map (algebraMap A Ω) G) := by
    rw [← MulEquiv.irreducible_iff (MvPolynomial.optionEquivLeft Ω σ), w668245, w927910]
    exact hprime.irreducible
  obtain ⟨a₁, ha₁, H⟩ := w888025.{w, _, _, _} Ω G hirr
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hg
  refine ⟨a₁ * g.coeff m, ?_, fun k _ _ hk => ?_⟩
  · intro h0
    have := congrArg (algebraMap A Ω) h0
    rw [map_mul, map_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · exact ha₁ ((map_eq_zero_iff _ hinj).mp h)
    · exact hm ((map_eq_zero_iff _ hinj).mp h)
  rw [map_mul] at hk
  have hk₁ : algebraMap A k a₁ ≠ 0 := left_ne_zero_of_mul hk
  have w815056 : algebraMap A k (g.coeff m) ≠ 0 := right_ne_zero_of_mul hk
  set w821864 := F.map (MvPolynomial.map (algebraMap A k))
  have w453064 : Irreducible w821864 := by
    have := H k hk₁
    rwa [← MulEquiv.irreducible_iff (MvPolynomial.optionEquivLeft k σ), w668245,
      w927910] at this
  have : IsDomain (AdjoinRoot w821864) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp w453064)
  have : IsDomain (k ⊗[A] AdjoinRoot F) := (w821417 k F).toMulEquiv.isDomain _
  refine ⟨inferInstance, fun h0 => ?_⟩
  have w795580 : w821864.degree ≠ 0 := by
    intro hd
    have hn : w821864.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some hd
    have h1 : w821864 = 1 := (hF.map _).natDegree_eq_zero.mp hn
    exact w453064.not_isUnit (h1 ▸ isUnit_one)
  have hgk : MvPolynomial.map (algebraMap A k) g ≠ 0 :=
    MvPolynomial.ne_zero_iff.mpr ⟨m, by rwa [MvPolynomial.coeff_map]⟩
  have := congrArg (w821417 k F) h0
  rw [w137820, map_zero] at this
  exact hgk (AdjoinRoot.of.injective_of_degree_ne_zero w795580 (this.trans (map_zero _).symm))

end w729997
