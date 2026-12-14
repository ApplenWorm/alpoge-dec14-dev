module
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section
namespace w387988.w430892.w577383
open MvPolynomial

private lemma w551638 {A σ : Type*} [CommRing A] (S : Finset σ)
    (p : σ → Polynomial A) (n : σ → ℕ) (h : ∀ s ∈ S, (p s).natDegree ≤ n s) :
    (∏ s ∈ S, p s).coeff (∑ s ∈ S, n s) = ∏ s ∈ S, (p s).coeff (n s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self a S))
        ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun s hs =>
          h s (Finset.mem_insert_of_mem hs))),
      ih fun s hs => h s (Finset.mem_insert_of_mem hs)]

private lemma w061639 {F A σ : Type*} [Field F] [CommRing A] [Algebra F A] [Fintype σ]
    {Q : MvPolynomial σ F} {d : ℕ} (hQ : Q.IsHomogeneous d) (a : σ → A) (b : σ → F) :
    (aeval (fun s => Polynomial.C (algebraMap F A (b s)) * Polynomial.X + Polynomial.C (a s)) Q).natDegree ≤ d ∧
    (aeval (fun s => Polynomial.C (algebraMap F A (b s)) * Polynomial.X + Polynomial.C (a s)) Q).coeff d =
      algebraMap F A (eval b Q) := by
  set L : σ → Polynomial A := fun s => Polynomial.C (algebraMap F A (b s)) * Polynomial.X + Polynomial.C (a s)
  have hL : ∀ s, (L s).natDegree ≤ 1 := fun s => Polynomial.natDegree_linear_le
  have w831488 : ∀ s, (L s).coeff 1 = algebraMap F A (b s) := fun s => by simp [L]
  have w295639 : ∀ e : σ →₀ ℕ, e.degree = d →
      (∏ s, L s ^ e s).natDegree ≤ d ∧ (∏ s, L s ^ e s).coeff d = algebraMap F A (∏ s, b s ^ e s) := by
    intro e he
    rw [Finsupp.degree_eq_sum] at he
    subst he
    refine ⟨(Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun s _ => ?_), ?_⟩
    · simpa using Polynomial.natDegree_pow_le_of_le (e s) (hL s)
    · have key := w551638 Finset.univ (fun s => L s ^ e s) (fun s => e s * 1)
        (fun s _ => Polynomial.natDegree_pow_le_of_le (e s) (hL s))
      simp only [Polynomial.coeff_pow_of_natDegree_le (hL _), w831488] at key
      simp only [mul_one] at key
      rw [key, map_prod]
      simp [map_pow]
  have hsum : aeval L Q = ∑ e ∈ Q.support,
      Polynomial.C (algebraMap F A (Q.coeff e)) * ∏ s, L s ^ e s := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Polynomial.algebraMap_apply]
  have w795580 : ∀ e ∈ Q.support, e.degree = d := fun e he => by
    rw [Finsupp.degree_eq_weight_one]; exact hQ (mem_support_iff.mp he)
  rw [hsum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_, ?_⟩
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (w295639 e (w795580 e he)).1
  · rw [Polynomial.finset_sum_coeff, eval_eq', map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Polynomial.coeff_C_mul, (w295639 e (w795580 e he)).2, map_mul]

private lemma w330224 {F ι σ : Type*} [Field F] {m : ℕ} (hm : 1 ≤ m)
    {v : σ → MvPolynomial ι F} (w573381 : ∀ s, (v s).IsHomogeneous m) (w578199 : ¬ AlgebraicIndependent F v) :
    ∃ Q : MvPolynomial σ F, Q ≠ 0 ∧ aeval v Q = 0 ∧ ∃ d, d ≠ 0 ∧ Q.IsHomogeneous d := by
  classical
  rw [algebraicIndependent_iff] at w578199
  push_neg at w578199
  obtain ⟨P, hP, hP0⟩ := w578199
  have hcomp : ∀ j, aeval v (homogeneousComponent j P) = homogeneousComponent (m * j) (aeval v P) := by
    intro j
    conv_rhs => rw [← sum_homogeneousComponent P]
    rw [map_sum, map_sum]
    have hx : ∀ i, aeval v (homogeneousComponent i P) ∈ homogeneousSubmodule ι F (m * i) :=
      fun i => (mem_homogeneousSubmodule _ _).mpr ((homogeneousComponent_isHomogeneous i P).aeval v w573381)
    simp_rw [homogeneousComponent_of_mem (hx _), mul_right_inj' (by omega : m ≠ 0)]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range, not_lt] at h
      simp [homogeneousComponent_eq_zero, show P.totalDegree < j by omega]
  obtain ⟨j, hj⟩ : ∃ j, homogeneousComponent j P ≠ 0 := by
    by_contra! h
    exact hP0 (by rw [← sum_homogeneousComponent P]; simp [h])
  refine ⟨homogeneousComponent j P, hj, by rw [hcomp, hP, map_zero], j, ?_,
    homogeneousComponent_isHomogeneous j P⟩
  rintro rfl
  apply hj
  have h0 := hcomp 0
  rw [hP, map_zero, homogeneousComponent_zero, aeval_C] at h0
  rw [homogeneousComponent_zero, (map_eq_zero_iff _ (algebraMap F (MvPolynomial ι F)).injective).mp h0, C_0]

private lemma w622437 {F B : Type*} [Field F] [CommRing B] [Algebra F B]
    {A₀ A₁ : Subalgebra F B} (hle : A₀ ≤ A₁) (hA : ∀ a ∈ A₁, IsIntegral A₀ a) {x : B}
    (hx : IsIntegral A₁ x) : IsIntegral A₀ x := by
  letI : Algebra A₀ A₁ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower A₀ A₁ B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral A₀ A₁ := ⟨fun a =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom A₀ A₁ B) (fun a b h => Subtype.ext h)).mp (hA a a.2)⟩
  exact isIntegral_trans x hx

private lemma w198453 {F ι : Type} [Field F] [Infinite F] {m : ℕ} (hm : 1 ≤ m)
    (V : Submodule F (MvPolynomial ι F)) (hV : V ≤ homogeneousSubmodule ι F m) (n : ℕ) :
    ∀ v : Fin n → MvPolynomial ι F, (∀ j, v j ∈ V) →
      (∀ i, IsIntegral (Algebra.adjoin F (Set.range v)) (X i : MvPolynomial ι F)) →
      ∃ k, ∃ u : Fin k → MvPolynomial ι F, (∀ j, u j ∈ V) ∧ AlgebraicIndependent F u ∧
        ∀ i, IsIntegral (Algebra.adjoin F (Set.range u)) (X i : MvPolynomial ι F) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v w012497 hint
  by_cases hind : AlgebraicIndependent F v
  · exact ⟨n, v, w012497, hind, hint⟩
  obtain ⟨Q, w307765, w715335, d, w579870, hQ⟩ :=
    w330224 hm (fun s => (mem_homogeneousSubmodule _ _).mp (hV (w012497 s))) hind
  obtain ⟨c, hc⟩ : ∃ c : Fin n → F, eval c Q ≠ 0 := by
    by_contra! h
    exact w307765 (MvPolynomial.funext fun x => by simp [h x])
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, c s₀ ≠ 0 := by
    by_contra! h
    have hc0 : c = 0 := funext h
    apply hc
    rw [hc0, eval_zero, constantCoeff_eq]
    exact hQ.coeff_eq_zero (by rw [map_zero]; exact Ne.symm w579870)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := s₀.pos; omega⟩
  let g : Fin (n' + 1) → MvPolynomial ι F := fun s => v s - (c s / c s₀) • v s₀
  let v' : Fin n' → MvPolynomial ι F := fun j => g (s₀.succAbove j)
  let w : MvPolynomial ι F := (c s₀)⁻¹ • v s₀
  let A := Algebra.adjoin F (Set.range v')
  have hgA : ∀ s, g s ∈ A := by
    intro s
    rcases Fin.eq_self_or_eq_succAbove s₀ s with rfl | ⟨j, rfl⟩
    · simp [g, div_self hs₀]
    · exact Algebra.subset_adjoin ⟨j, rfl⟩
  have w580279 : ∀ s, v s = g s + c s • w := by
    intro s
    simp only [g, w, smul_smul, div_eq_mul_inv, sub_add_cancel]
  have w056385 : IsIntegral A w := by
    obtain ⟨w795580, hcoeff⟩ := w061639 hQ (fun s => (⟨g s, hgA s⟩ : A)) c
    set p := aeval (fun s => Polynomial.C (algebraMap F A (c s)) * Polynomial.X +
      Polynomial.C (⟨g s, hgA s⟩ : A)) Q with hp
    have w713276 : algebraMap F A (eval c Q) ≠ 0 := fun h => hc ((algebraMap F A).injective (by rw [h, map_zero]))
    have w083233 : p.natDegree = d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero w795580 (hcoeff ▸ w713276)
    have hlead : p.leadingCoeff = algebraMap F A (eval c Q) := by
      rw [Polynomial.leadingCoeff, w083233, hcoeff]
    have key : ((Polynomial.aeval w).restrictScalars F).comp (aeval (fun s => Polynomial.C (algebraMap F A (c s)) *
        Polynomial.X + Polynomial.C (⟨g s, hgA s⟩ : A))) = aeval v := by
      ext s
      simp only [AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply, map_add, map_mul,
        Polynomial.aeval_C, Polynomial.aeval_X]
      rw [w580279 s, Algebra.smul_def, IsScalarTower.algebraMap_apply F A (MvPolynomial ι F), add_comm]
      rfl
    have w683248 : Polynomial.aeval w p = 0 := by
      have := DFunLike.congr_fun key Q
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
      rw [hp, this, w715335]
    refine ⟨Polynomial.C (algebraMap F A (eval c Q)⁻¹) * p,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_, ?_⟩
    · rw [hlead, ← map_mul, inv_mul_cancel₀ hc, map_one]
    · rw [← Polynomial.aeval_def, map_mul, w683248, mul_zero]
  have w057364 : ∀ s, IsIntegral A (v s) := by
    intro s
    rw [w580279 s, Algebra.smul_def]
    refine IsIntegral.add ?_ (IsIntegral.mul ?_ w056385)
    · exact isIntegral_algebraMap (x := (⟨g s, hgA s⟩ : A))
    · rw [IsScalarTower.algebraMap_apply F A (MvPolynomial ι F)]
      exact isIntegral_algebraMap
  have hA₁ : ∀ x ∈ Algebra.adjoin F (Set.range v), IsIntegral A x := by
    intro x hx
    have hle : Algebra.adjoin F (Set.range v) ≤ (integralClosure A (MvPolynomial ι F)).restrictScalars F :=
      Algebra.adjoin_le (Set.range_subset_iff.mpr w057364)
    exact hle hx
  have hle : A ≤ Algebra.adjoin F (Set.range v) :=
    Algebra.adjoin_le (Set.range_subset_iff.mpr fun j =>
      show v (s₀.succAbove j) - (c (s₀.succAbove j) / c s₀) • v s₀ ∈ Algebra.adjoin F (Set.range v) from
        Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_range_self _))
          (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self _)) _))
  exact ih n' (Nat.lt_succ_self n') v' (fun j => V.sub_mem (w012497 _) (V.smul_mem _ (w012497 _)))
    (fun i => w622437 hle hA₁ (hint i))

theorem w293326 {F ι κ : Type} [Field F] [Infinite F] [Fintype ι] [Fintype κ]
    (f : κ → MvPolynomial ι F) {m : ℕ} (hm : 1 ≤ m) (hf : ∀ k, (f k).IsHomogeneous m)
    (hint : ∀ i, IsIntegral (Algebra.adjoin F (Set.range f)) (X i : MvPolynomial ι F)) :
    ∃ y : ι → MvPolynomial ι F, (∀ l, (y l).IsHomogeneous m ∧ y l ∈ Submodule.span F (Set.range f)) ∧
      AlgebraicIndependent F y ∧ ∀ i, IsIntegral (Algebra.adjoin F (Set.range y)) (X i : MvPolynomial ι F) := by
  classical
  have hV : Submodule.span F (Set.range f) ≤ homogeneousSubmodule ι F m :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k => (mem_homogeneousSubmodule _ _).mpr (hf k))
  have hrange : Set.range (f ∘ (Fintype.equivFin κ).symm) = Set.range f :=
    (Fintype.equivFin κ).symm.surjective.range_comp f
  obtain ⟨k, u, huV, hu, w121225⟩ := w198453 hm _ hV _ (f ∘ (Fintype.equivFin κ).symm)
    (fun j => Submodule.subset_span ⟨_, rfl⟩) (by rw [hrange]; exact hint)
  have hbasis : IsTranscendenceBasis F u := by
    refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hu, ?_⟩
    have : Algebra.IsIntegral (Algebra.adjoin F (Set.range u)) (MvPolynomial ι F) := by
      refine ⟨fun x => ?_⟩
      have hle : Algebra.adjoin F (Set.range (X : ι → MvPolynomial ι F)) ≤
          (integralClosure (Algebra.adjoin F (Set.range u)) (MvPolynomial ι F)).restrictScalars F :=
        Algebra.adjoin_le (Set.range_subset_iff.mpr w121225)
      rw [MvPolynomial.adjoin_range_X] at hle
      exact hle Algebra.mem_top
    infer_instance
  have hcard : k = Fintype.card ι := by
    have := hbasis.cardinalMk_eq (IsTranscendenceBasis.mvPolynomial ι F)
    simpa using this
  subst hcard
  let e := Fintype.equivFin ι
  refine ⟨u ∘ e, fun l => ⟨(mem_homogeneousSubmodule _ _).mp (hV (huV _)), huV _⟩,
    hu.comp e e.injective, ?_⟩
  rw [e.surjective.range_comp]
  exact w121225

end w387988.w430892.w577383
