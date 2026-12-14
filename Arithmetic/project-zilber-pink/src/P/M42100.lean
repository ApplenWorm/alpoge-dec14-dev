module

public import P.M48761
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Ideal.GoingDown

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w838338
open MvPolynomial

namespace w664608

variable {ι A : Type} [DecidableEq ι] [CommRing A] (T : Finset ι)

def w502063 : ι ≃ {l // l ∉ T} ⊕ T :=
  (Equiv.sumCompl (· ∈ T)).symm.trans (Equiv.sumComm _ _)

lemma w237354 (j : {l // l ∉ T}) : w502063 T j.1 = Sum.inl j := by
  simp [w502063, Equiv.sumCompl_symm_apply_of_neg, j.2]

lemma w785105 (t : T) : w502063 T t.1 = Sum.inr t := by
  simp [w502063, Equiv.sumCompl_symm_apply_of_pos, t.2]

def split : MvPolynomial ι A ≃ₐ[A] MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  (renameEquiv A (w502063 T)).trans (sumAlgEquiv A _ _)

lemma w050673 (f : MvPolynomial T A) : split T (rename Subtype.val f) = C f := by
  have h : ((split T).toAlgHom.comp (rename Subtype.val) : MvPolynomial T A →ₐ[A] _) =
      IsScalarTower.toAlgHom A (MvPolynomial T A) _ := by
    ext t
    simp [split, w785105, sumAlgEquiv_X_inr]
  simpa using congr($h f)

lemma w774248 (j : {l // l ∉ T}) (p : MvPolynomial ι A) :
    pderiv j (split T p) = split T (pderiv (j : ι) p) := by
  simp only [split, AlgEquiv.trans_apply, renameEquiv_apply, pderiv_sumAlgEquiv]
  rw [← w237354, pderiv_rename (w502063 T).injective]

variable [Fintype ι] (ρ : ι → MvPolynomial ι A)

def equations (i : {l // l ∉ T}) : MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  split T (ρ i)

abbrev w327471 := MvPolynomial {l // l ∉ T} (MvPolynomial T A) ⧸ Ideal.span (Set.range (equations T ρ))

def v863302 : Algebra.PreSubmersivePresentation (MvPolynomial T A) (w327471 T ρ) {l // l ∉ T} {l // l ∉ T} :=
  .naive id Function.injective_id

lemma w716602 :
    (v863302 T ρ).jacobian = Ideal.Quotient.mk _ (split T (w252790 T ρ)) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have hM : (v863302 T ρ).jacobiMatrix =
      (Matrix.map (fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)) (split T)).transpose := by
    ext i j : 1
    change _ = split T (pderiv (i : ι) (ρ j))
    simp [v863302, equations, w774248]
  have h := RingHom.map_det (split T).toRingHom fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)
  rw [hM, Matrix.det_transpose, w252790]
  exact congrArg (Ideal.Quotient.mk _) h.symm

abbrev w123002 := Localization.Away (v863302 T ρ).jacobian

instance flat : Module.Flat (MvPolynomial T A) (w123002 T ρ) := by
  have hunit : IsUnit ((Algebra.PreSubmersivePresentation.localizationAway (w123002 T ρ)
      (v863302 T ρ).jacobian).comp (v863302 T ρ)).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    have h := IsLocalization.map_units (w123002 T ρ)
      (⟨_, 1, pow_one _⟩ : Submonoid.powers (v863302 T ρ).jacobian)
    exact h.mul h
  have : Algebra.IsStandardSmooth (MvPolynomial T A) (w123002 T ρ) :=
    ⟨_, _, inferInstance, inferInstance, ⟨⟨_, hunit⟩⟩⟩
  exact Algebra.Smooth.flat _ _

end w664608
open w664608 in
theorem w161596 : w664608 := by
  intro ι A _ _ _ _ T ρ P hP hρ w513829
  let J := Ideal.span (Set.range (equations T ρ))
  let P' : Ideal (MvPolynomial {l // l ∉ T} (MvPolynomial T A)) := P.comap (split T).symm
  have hP' : P'.IsPrime := Ideal.comap_isPrime _ _
  have hJP : J ≤ P' := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [P', equations] using hρ i i.2
  have w441061 : RingHom.ker (Ideal.Quotient.mk J) ≤ P' := by rw [Ideal.mk_ker]; exact hJP
  let P'' := P'.map (Ideal.Quotient.mk J)
  have hP'' : P''.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective w441061
  have hcomap : P''.comap (Ideal.Quotient.mk J) = P' := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 w441061]
  have hr : (v863302 T ρ).jacobian ∉ P'' := by
    rw [w716602]
    intro h
    have h' : split T (w252790 T ρ) ∈ P' := by rw [← hcomap]; exact h
    exact w513829 (by simpa [P'] using h')
  have hdisj : Disjoint (Submonoid.powers (v863302 T ρ).jacobian : Set (w327471 T ρ)) P'' := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    exact hr (hP''.mem_of_pow_mem n h)
  let PB := P''.map (algebraMap (w327471 T ρ) (w123002 T ρ))
  have w982678 : PB.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ _ hP'' hdisj
  have w563765 : PB.under (w327471 T ρ) = P'' := IsLocalization.under_map_of_isPrime_disjoint _ _ hP'' hdisj
  have : Algebra.HasGoingDown (MvPolynomial T A) (w123002 T ρ) := Algebra.HasGoingDown.of_flat
  obtain ⟨Q, w227398, hQ, w338072⟩ : ∃ Q ≤ PB, Q.IsPrime ∧ Q.under (MvPolynomial T A) = ⊥ := by
    by_cases h : PB.under (MvPolynomial T A) = ⊥
    · exact ⟨PB, le_rfl, w982678, h⟩
    · obtain ⟨Q, w227398, hQ, w070215⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt
        (p := (⊥ : Ideal (MvPolynomial T A))) PB (bot_lt_iff_ne_bot.2 h)
      exact ⟨Q, w227398, hQ, w070215.over.symm⟩
  let φ : MvPolynomial ι A →+* w123002 T ρ :=
    (algebraMap (w327471 T ρ) (w123002 T ρ)).comp ((Ideal.Quotient.mk J).comp (split T).toRingHom)
  refine ⟨Q.comap φ, Ideal.comap_isPrime _ _, fun x hx => ?_, fun i hi => ?_, fun f hf => ?_⟩
  · have h1 : Ideal.Quotient.mk J (split T x) ∈ P'' := by rw [← w563765]; exact w227398 hx
    have h2 : split T x ∈ P' := by rw [← hcomap]; exact h1
    simpa [P'] using h2
  · have h0 : Ideal.Quotient.mk J (split T (ρ i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
    change algebraMap (w327471 T ρ) (w123002 T ρ) (Ideal.Quotient.mk J (split T (ρ i))) ∈ Q
    rw [h0, map_zero]
    exact Q.zero_mem
  · have h1 : φ (rename Subtype.val f) = algebraMap (MvPolynomial T A) (w123002 T ρ) f := by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial T A) (w327471 T ρ) (w123002 T ρ)]
      change algebraMap (w327471 T ρ) (w123002 T ρ) (Ideal.Quotient.mk J (split T (rename Subtype.val f))) = _
      rw [w050673]
      rfl
    have h2 : f ∈ Q.under (MvPolynomial T A) := by
      rw [Ideal.under, Ideal.mem_comap, ← h1]
      exact hf
    rwa [w338072, Ideal.mem_bot] at h2

end w439130.v262029.w374723.w838338
