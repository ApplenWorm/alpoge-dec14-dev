module
public import P.M14201

@[expose] public section

noncomputable section
namespace w077334.v734797
namespace w504890
open scoped Polynomial

section Poly
variable {B : Type*} [CommRing B]

theorem w162544 {ι : Type*} (s : Finset ι) (g : ι → B[X]) (e : ι → ℕ)
    (h : ∀ i ∈ s, (g i).natDegree ≤ e i) :
    (∏ i ∈ s, g i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (g i).coeff (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self a s)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]
    exact (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem v087207 {σ K : Type*} [Fintype σ] [CommRing K] (f : K →+* B) (w : σ → B) (μ : σ → K)
    (P : MvPolynomial σ K) :
    (MvPolynomial.eval₂ (Polynomial.C.comp f)
        (fun i => Polynomial.C (f (μ i)) * Polynomial.X + Polynomial.C (w i)) P).natDegree ≤ P.totalDegree ∧
      (MvPolynomial.eval₂ (Polynomial.C.comp f)
        (fun i => Polynomial.C (f (μ i)) * Polynomial.X + Polynomial.C (w i)) P).coeff P.totalDegree =
        f (MvPolynomial.eval μ (MvPolynomial.homogeneousComponent P.totalDegree P)) := by
  set L : σ → B[X] := fun i => Polynomial.C (f (μ i)) * Polynomial.X + Polynomial.C (w i)
  have hL : ∀ i, (L i).natDegree ≤ 1 := fun i => by simp only [L]; compute_degree
  have w831488 : ∀ i, (L i).coeff 1 = f (μ i) := fun i => by simp [L]
  have w295639 : ∀ m : σ →₀ ℕ, (∏ i, L i ^ m i).natDegree ≤ m.degree ∧
      (∏ i, L i ^ m i).coeff m.degree = ∏ i, f (μ i) ^ m i := by
    intro m
    have hb : ∀ i ∈ Finset.univ, (L i ^ m i).natDegree ≤ m i * 1 :=
      fun i _ => Polynomial.natDegree_pow_le_of_le _ (hL i)
    rw [Finsupp.degree_eq_sum]
    refine ⟨(Polynomial.natDegree_prod_le _ _).trans (by simpa using Finset.sum_le_sum hb), ?_⟩
    have h2 := w162544 Finset.univ (fun i => L i ^ m i) (fun i => m i * 1) hb
    simp only [mul_one] at h2
    rw [h2]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h3 := Polynomial.coeff_pow_of_natDegree_le (m := m i) (hL i)
    rwa [mul_one, w831488] at h3
  have w795580 : ∀ m ∈ P.support, m.degree ≤ P.totalDegree := fun m hm => by
    rw [Finsupp.degree_apply]; exact MvPolynomial.le_totalDegree hm
  rw [MvPolynomial.eval₂_eq']
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((w295639 m).1.trans (w795580 m hm)), ?_⟩
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [RingHom.comp_apply, Polynomial.coeff_C_mul]
  split_ifs with hd
  · rw [← hd, (w295639 m).2, MvPolynomial.eval_monomial, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
    simp [map_pow]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
    exact (w295639 m).1.trans_lt (lt_of_le_of_ne (w795580 m hm) hd)

end Poly

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

theorem w315834 {σ : Type*} [Fintype σ] (R : Subalgebra K A) (w : σ → R) (μ : σ → K) (t : A)
    (P : MvPolynomial σ K) (hP : MvPolynomial.aeval (fun i => (w i : A) + μ i • t) P = 0)
    (hμ : MvPolynomial.eval μ (MvPolynomial.homogeneousComponent P.totalDegree P) ≠ 0) : IsIntegral R t := by
  obtain ⟨w795580, hcoeff⟩ := v087207 (algebraMap K R) w μ P
  set c := MvPolynomial.eval μ (MvPolynomial.homogeneousComponent P.totalDegree P)
  set Q := MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap K R))
    (fun i => Polynomial.C (algebraMap K R (μ i)) * Polynomial.X + Polynomial.C (w i)) P
  have h1 : (Polynomial.aeval t : R[X] →ₐ[R] A).toRingHom.comp (Polynomial.C.comp (algebraMap K R)) =
      algebraMap K A := by
    ext a; simp
  have h2 : (Polynomial.aeval t : R[X] →ₐ[R] A).toRingHom ∘
      (fun i => Polynomial.C (algebraMap K R (μ i)) * Polynomial.X + Polynomial.C (w i)) =
      fun i => (w i : A) + μ i • t := by
    funext i; simp [Algebra.smul_def, add_comm]
  have hQ : Polynomial.aeval t Q = 0 := by
    rw [← hP, MvPolynomial.aeval_def, ← h1, ← h2]
    exact MvPolynomial.eval₂_comp_left _ _ _ _
  refine ⟨Polynomial.C (algebraMap K R c⁻¹) * Q, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _
    ((Polynomial.natDegree_C_mul_le _ _).trans w795580) ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul, hcoeff, ← map_mul, inv_mul_cancel₀ hμ, map_one]
  · rw [Polynomial.eval₂_mul, ← Polynomial.aeval_def t Q, hQ, mul_zero]

theorem w060488 [Infinite K] {σ : Type*} {Q : MvPolynomial σ K} (hQ : Q ≠ 0) (j : σ) :
    ∃ μ : σ → K, MvPolynomial.eval μ Q ≠ 0 ∧ μ j ≠ 0 := by
  by_contra h
  push Not at h
  refine mul_ne_zero hQ (MvPolynomial.X_ne_zero j) (MvPolynomial.funext fun μ => ?_)
  by_cases hq : MvPolynomial.eval μ Q = 0
  · simp [hq]
  · simp [h μ hq]

theorem w321573 {σ : Type*} {P : MvPolynomial σ K} (hP : P ≠ 0) :
    MvPolynomial.homogeneousComponent P.totalDegree P ≠ 0 := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup P.support
    (Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hP)) (fun s => s.sum fun _ e => e)
  intro h
  have h1 := congrArg (fun p : MvPolynomial σ K => p.coeff m) h
  have hd : m.degree = P.totalDegree := by rw [MvPolynomial.totalDegree, hmax, Finsupp.degree_apply]; rfl
  simp [MvPolynomial.coeff_homogeneousComponent, hd] at h1
  exact MvPolynomial.mem_support_iff.mp hm h1

theorem w981848 {R S : Subalgebra K A} (hR : ∀ r ∈ R, IsIntegral S r) {x : A}
    (hx : IsIntegral R x) : IsIntegral S x := by
  let φ : R →+* integralClosure S A :=
    { toFun := fun r => ⟨r, (mem_integralClosure_iff S A).mpr (hR r r.2)⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have h : IsIntegral (integralClosure S A) x :=
    IsIntegral.map_of_comp_eq φ (RingHom.id A) (by ext; rfl) hx
  exact isIntegral_trans x h

theorem w924115 {S : Subalgebra K A} {x : A} (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : S))

theorem w703987 [Infinite K] [Nontrivial A] (n : ℕ) : ∀ z : Fin n → A, ∃ (m : ℕ) (ψ : Fin m → A),
    AlgebraicIndependent K ψ ∧ (∀ i, ψ i ∈ Submodule.span K (Set.range z)) ∧
      ∀ x ∈ Algebra.adjoin K (Set.range z), IsIntegral (Algebra.adjoin K (Set.range ψ)) x := by
  induction n with
  | zero =>
    intro z
    exact ⟨0, z, algebraicIndependent_empty_type, fun i => Submodule.subset_span ⟨i, rfl⟩,
      fun _ hx => w924115 hx⟩
  | succ k ih =>
    intro z
    by_cases hz : AlgebraicIndependent K z
    · exact ⟨k + 1, z, hz, fun i => Submodule.subset_span ⟨i, rfl⟩, fun _ hx => w924115 hx⟩
    obtain ⟨P, hP0, hP⟩ : ∃ P, P ≠ 0 ∧ MvPolynomial.aeval z P = 0 := by
      rw [algebraicIndependent_iff] at hz
      push Not at hz
      obtain ⟨p, h1, h2⟩ := hz
      exact ⟨p, h2, h1⟩
    obtain ⟨μ, hμ, hlast⟩ := w060488 (w321573 hP0) (Fin.last k)
    set t := (μ (Fin.last k))⁻¹ • z (Fin.last k) with w467053
    set z' : Fin k → A := fun i => z i.castSucc - μ i.castSucc • t
    obtain ⟨m, ψ, hind, w477261, hint⟩ := ih z'
    have w303243 : ∀ i, z' i ∈ Submodule.span K (Set.range z) := fun i =>
      Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
    refine ⟨m, ψ, hind, fun i => Submodule.span_le.mpr (Set.range_subset_iff.mpr w303243) (w477261 i), ?_⟩
    set R := Algebra.adjoin K (Set.range z')
    have hw : ∀ i, z i - μ i • t ∈ R := by
      intro i
      induction i using Fin.lastCases with
      | last =>
        rw [w467053, smul_smul, mul_inv_cancel₀ hlast, one_smul, sub_self]
        exact R.zero_mem
      | cast i => exact Algebra.subset_adjoin ⟨i, rfl⟩
    have ht : IsIntegral R t := by
      refine w315834 R (fun i => ⟨_, hw i⟩) μ t P ?_ hμ
      simpa only [sub_add_cancel] using hP
    have w484762 : ∀ x ∈ Algebra.adjoin K (Set.range z), IsIntegral R x := by
      intro x hx
      refine (Algebra.adjoin_le (S := (integralClosure R A).restrictScalars K)
        (Set.range_subset_iff.mpr fun i => ?_) hx : x ∈ integralClosure R A)
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars, mem_integralClosure_iff, ← sub_add_cancel (z i) (μ i • t)]
      exact (w924115 (hw i)).add (ht.smul _)
    exact fun x hx => w981848 hint (w484762 x hx)

end w504890

theorem w099570 : w504890 := by
  intro K A ι _ _ _ _ _ _ z hz
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hr : Set.range (z ∘ e.symm) = Set.range z := e.symm.surjective.range_comp z
  obtain ⟨m, ψ, hind, w477261, hint⟩ := w504890.w703987 (K := K) n (z ∘ e.symm)
  refine ⟨m, ψ, hind, fun i => hr ▸ w477261 i, ⟨fun x => hint x ?_⟩⟩
  rw [hr, hz]
  exact Algebra.mem_top

end w077334.v734797
