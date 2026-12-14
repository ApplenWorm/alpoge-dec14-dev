module
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

noncomputable section
namespace w387988.w430892.w577383
open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private def w484003 {ι : Type} [Fintype ι] {k : ℕ} (α : ι → Fin k) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (α l : ℕ)

private lemma w411820 {ι : Type} [Fintype ι] {k : ℕ} :
    Function.Injective (w484003 (ι := ι) (k := k)) := by
  intro α β h
  funext l
  exact Fin.ext (by simpa [w484003] using congrArg (fun s : ι →₀ ℕ => s l) h)

private lemma w565727 {F ι : Type} [Field F] [Fintype ι] (y : ι → MvPolynomial ι F)
    {k : ℕ} (α : ι → Fin k) :
    aeval y (monomial (w484003 α) (1 : F)) = ∏ l, y l ^ (α l : ℕ) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [w484003]

private lemma w830780 {F ι : Type} [Field F] (y : ι → MvPolynomial ι F) {m : ℕ}
    (hm : 1 ≤ m) (hy : ∀ l, (y l).IsHomogeneous m) {a : MvPolynomial ι F}
    (ha : a ∈ Algebra.adjoin F (Set.range y)) :
    a - C (constantCoeff a) ∈ Ideal.span (Set.range y) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    have h0 : constantCoeff (y l) = 0 := by
      rw [constantCoeff_eq]
      exact (hy l).coeff_eq_zero (fun h => by simp at h; omega)
    simpa [h0] using Ideal.subset_span (Set.mem_range_self l)
  | algebraMap r => simp [algebraMap_eq]
  | add x z _ _ hx hz =>
    convert add_mem hx hz using 1
    simp only [map_add]
    ring
  | mul x z _ _ hx hz =>
    convert add_mem (Ideal.mul_mem_right z _ hx) (Ideal.mul_mem_left _ (C (constantCoeff x)) hz) using 1
    simp only [map_mul]
    ring

private lemma v071195 {F ι : Type} [Field F] [Fintype ι] (y : ι → MvPolynomial ι F) {m : ℕ}
    (hy : ∀ l, (y l).IsHomogeneous m) (hind : AlgebraicIndependent F y) (b : ι) :
    ∃ P : Polynomial (Algebra.adjoin F (Set.range y)), P ≠ 0 ∧
      P.natDegree < (Fintype.card ι * m + 1) ^ Fintype.card ι ∧
      Polynomial.aeval (X b : MvPolynomial ι F) P = 0 := by
  classical
  set n := Fintype.card ι with hn
  set D := (n * m + 1) ^ n with hD
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 ⟨b⟩
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ (by omega)
  set T := D - 1 + n * (D * m) with hT
  let v : Fin D × (ι → Fin (D + 1)) → MvPolynomial ι F :=
    fun k => (∏ l, y l ^ (k.2 l : ℕ)) * X b ^ (k.1 : ℕ)
  have w495187 : ∀ k, (v k).totalDegree ≤ T := by
    intro k
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have h1 : (∏ l, y l ^ (k.2 l : ℕ)).totalDegree ≤ n * (D * m) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ l, (y l ^ (k.2 l : ℕ)).totalDegree ≤ ∑ _l : ι, D * m := by
            refine Finset.sum_le_sum fun l _ => (totalDegree_pow _ _).trans ?_
            exact Nat.mul_le_mul (by omega) (hy l).totalDegree_le
        _ = n * (D * m) := by simp [hn]
    have h2 : (k.1 : ℕ) ≤ D - 1 := by omega
    omega
  let φ : MvPolynomial ι F →ₗ[F] ((ι → Fin (T + 1)) → F) := LinearMap.pi fun t => lcoeff F (w484003 t)
  have hcard : Module.finrank F ((ι → Fin (T + 1)) → F) < Fintype.card (Fin D × (ι → Fin (D + 1))) := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← hn]
    have w857782 : T + 1 = D * (n * m + 1) := by
      have : T + 1 = D + n * (D * m) := by omega
      rw [this]; ring
    rw [w857782, mul_pow, ← hD]
    calc D ^ n * D = D * D ^ n := mul_comm _ _
      _ < D * (D + 1) ^ n := mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by omega)) (by omega)
  have w578199 : ¬ LinearIndependent F (φ ∘ v) := fun h => (h.fintype_card_le_finrank).not_gt hcard
  obtain ⟨g, hg, w450000, w532320⟩ := Fintype.not_linearIndependent_iff.1 w578199
  have hQ : ∑ k, g k • v k = 0 := by
    have hφ : φ (∑ k, g k • v k) = 0 := by simpa [map_sum] using hg
    suffices h : ∀ s, (∑ k, g k • v k).coeff s = 0 by ext s; rw [h]; simp
    intro s
    by_cases hs : ∀ l, s l ≤ T
    · have := congrFun hφ (fun l => ⟨s l, by have := hs l; omega⟩)
      have w671154 : w484003 (fun l => (⟨s l, by have := hs l; omega⟩ : Fin (T + 1))) = s := by
        ext l; simp [w484003]
      simpa [φ, w671154] using this
    · push_neg at hs
      obtain ⟨l, hl⟩ := hs
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [coeff_smul, coeff_eq_zero_of_totalDegree_lt
        ((w495187 k).trans_lt (hl.trans_le (Finsupp.le_degree l s))), smul_zero]
  let q : Fin D → MvPolynomial ι F :=
    fun i => ∑ α : ι → Fin (D + 1), g (i, α) • monomial (w484003 α) (1 : F)
  let P : Polynomial (Algebra.adjoin F (Set.range y)) :=
    ∑ i : Fin D, Polynomial.monomial (i : ℕ) (hind.aevalEquiv (q i))
  have hcoeff : P.coeff w450000.1 = hind.aevalEquiv (q w450000.1) := by
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Fin.val_inj]
    simp
  have w190203 : q w450000.1 ≠ 0 := by
    intro h
    have := congrArg (fun p : MvPolynomial ι F => p.coeff (w484003 w450000.2)) h
    simp only [q, coeff_sum, coeff_smul, coeff_monomial, w411820.eq_iff] at this
    simp at this
    exact w532320 this
  refine ⟨P, fun h => w190203 ?_, ?_, ?_⟩
  · have := hcoeff
    rw [h, Polynomial.coeff_zero] at this
    exact hind.aevalEquiv.injective (by rw [← this, map_zero])
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (n := D - 1) _ _ fun i _ =>
      (Polynomial.natDegree_monomial_le _).trans (by have := i.isLt; omega)) (by omega)
  · have w220495 : ∀ i : Fin D, Polynomial.aeval (X b : MvPolynomial ι F)
        (Polynomial.monomial (i : ℕ) (hind.aevalEquiv (q i))) = ∑ α : ι → Fin (D + 1), g (i, α) • v (i, α) := by
      intro i
      rw [Polynomial.aeval_monomial, AlgebraicIndependent.algebraMap_aevalEquiv]
      simp only [q, map_sum, map_smul, w565727, Finset.sum_mul, smul_mul_assoc, v]
    rw [map_sum, Finset.sum_congr rfl fun i _ => w220495 i,
      ← Fintype.sum_prod_type' (f := fun i α => g (i, α) • v (i, α))]
    exact hQ

private lemma w756464 {F ι : Type} [Field F] (y : ι → MvPolynomial ι F) {m : ℕ}
    (hm : 1 ≤ m) (hy : ∀ l, (y l).IsHomogeneous m) (b : ι)
    (hint : IsIntegral (Algebra.adjoin F (Set.range y)) (X b : MvPolynomial ι F)) :
    X b ^ (minpoly (Algebra.adjoin F (Set.range y)) (X b : MvPolynomial ι F)).natDegree ∈
      Ideal.span (Set.range y) := by
  classical
  set p := minpoly (Algebra.adjoin F (Set.range y)) (X b : MvPolynomial ι F) with hp
  set d := p.natDegree with hd
  let c : ℕ → MvPolynomial ι F := fun i => ((p.coeff i : Algebra.adjoin F (Set.range y)) : MvPolynomial ι F)
  have w513829 : (Ideal.span (Set.range y)).IsHomogeneous (homogeneousSubmodule ι F) :=
    Ideal.homogeneous_span _ _ (by
      rintro _ ⟨l, rfl⟩
      exact ⟨m, (mem_homogeneousSubmodule m _).2 (hy l)⟩)
  have hsum : ∑ i ∈ Finset.range (d + 1), c i * X b ^ i = 0 := by
    have := minpoly.aeval (Algebra.adjoin F (Set.range y)) (X b : MvPolynomial ι F)
    rw [Polynomial.aeval_eq_sum_range] at this
    simpa [c, Algebra.smul_def] using this
  have hcd : (C (constantCoeff (c d)) : MvPolynomial ι F) = 1 := by
    have w295639 : p.Monic := minpoly.monic hint
    simp [c, hd, w295639.coeff_natDegree, w295639.leadingCoeff]
  have hsplit : ∀ i, homogeneousComponent d (c i * X b ^ i) =
      (if d = i then C (constantCoeff (c i)) * X b ^ i else 0) +
        homogeneousComponent d ((c i - C (constantCoeff (c i))) * X b ^ i) := by
    intro i
    rw [← homogeneousComponent_of_mem (m := d)
      ((mem_homogeneousSubmodule i _).2 (isHomogeneous_C_mul_X_pow _ _ _)), ← map_add]
    congr 1
    ring
  have hX : X b ^ d + ∑ i ∈ Finset.range (d + 1),
      homogeneousComponent d ((c i - C (constantCoeff (c i))) * X b ^ i) = 0 := by
    have h0 := congrArg (homogeneousComponent d) hsum
    rw [map_zero, map_sum, Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib] at h0
    simpa [hcd] using h0
  rw [eq_neg_of_add_eq_zero_left hX]
  exact neg_mem (Ideal.sum_mem _ fun i _ => homogeneousComponent_mem_of_mem w513829
    (Ideal.mul_mem_right _ _ (w830780 y hm hy (p.coeff i).2)) d)

theorem w697977 {F ι : Type} [Field F] [Fintype ι] (y : ι → MvPolynomial ι F) {m : ℕ}
    (hm : 1 ≤ m) (hy : ∀ l, (y l).IsHomogeneous m) (hind : AlgebraicIndependent F y) (b : ι)
    (hint : IsIntegral (Algebra.adjoin F (Set.range y)) (X b : MvPolynomial ι F)) :
    ∃ N, 1 ≤ N ∧ N ≤ (Fintype.card ι * m + 1) ^ Fintype.card ι ∧ X b ^ N ∈ Ideal.span (Set.range y) := by
  classical
  obtain ⟨P, hP0, hPdeg, hP⟩ := v071195 y hy hind b
  haveI : UniqueFactorizationMonoid (Algebra.adjoin F (Set.range y)) :=
    hind.aevalEquiv.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hdvd := minpoly.isIntegrallyClosed_dvd hint hP
  have hle := Polynomial.natDegree_le_of_dvd hdvd hP0
  exact ⟨_, minpoly.natDegree_pos hint, by omega, w756464 y hm hy b hint⟩

end w387988.w430892.w577383
