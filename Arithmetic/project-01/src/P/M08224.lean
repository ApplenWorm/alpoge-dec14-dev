module
public import P.M80592
public import P.M50026

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w439130.w056416

variable {g : ℕ}

private theorem w120021 {σ : Type*} (v : σ → ℂ) (m : σ →₀ ℕ) (c : ℚ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) (monomial m c) : Polynomial ℂ) =
      Polynomial.C (aeval v (monomial m c)) * Polynomial.X ^ m.degree := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.degree_apply]
  simp only [mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow, Finset.prod_pow_eq_pow_sum,
    Polynomial.algebraMap_apply, map_mul, map_prod, mul_assoc]

private theorem w966711 {σ : Type*} (v : σ → ℂ) (P : MvPolynomial σ ℚ) (k : ℕ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) P : Polynomial ℂ).coeff k =
      aeval v (homogeneousComponent k P) := by
  classical
  rw [homogeneousComponent_apply, map_sum, Finset.sum_filter]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [w120021, Polynomial.coeff_C_mul_X_pow]
  by_cases h : m.degree = k
  · simp only [h, ↓reduceIte]
  · simp only [h, Ne.symm h, ↓reduceIte]

private theorem w095801 {σ : Type*} (v : σ → ℂ) (P : MvPolynomial σ ℚ) (t : ℂ) :
    (aeval (fun a => Polynomial.C (v a) * Polynomial.X) P : Polynomial ℂ).eval t =
      aeval (fun a => t * v a) P := by
  have h := comp_aeval_apply (f := fun a => Polynomial.C (v a) * Polynomial.X)
    ((Polynomial.aeval t).restrictScalars ℚ) P
  rw [AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval] at h
  rw [h]
  refine congrArg (fun w => aeval w P) (funext fun a => ?_)
  simp only [AlgHom.restrictScalars_apply, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply]
  exact mul_comm _ _

private theorem w141135 {M : ℕ} (P : MvPolynomial (w935068 g M) ℚ) (x : w144373 g) :
    (aeval (w252331 M) P).1 x = aeval (fun a => x.1 none * w667951 M (w144437 x.1) a) P := by
  have h := comp_aeval_apply (f := w252331 (g := g) M) ((w999892.v080867 x).restrictScalars ℚ) P
  rw [AlgHom.restrictScalars_apply] at h
  change w999892.v080867 x _ = _
  rw [h]
  exact congrArg (fun w => aeval w P) (funext fun a => w025360 M a x)

private theorem w437192 {M : ℕ} {s : Finset (w034115 g)}
    (hs : (w666587 g M : Set (w034115 g)) =
      Submodule.span (Algebra.adjoin ℚ (Set.range (w252331 (g := g) M))) (s : Set (w034115 g)))
    (f : Frame g M) :
    ∃ q : Polynomial (MvPolynomial (w935068 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (w277345 g * (q.natDegree - i))) ∧
      ∀ τ, w137641 τ →
        (q.map (aeval (R := ℚ) (w667951 M τ)).toRingHom).eval (w593078 M τ f) = 0 := by
  classical
  set A := Algebra.adjoin ℚ (Set.range (w252331 (g := g) M))
  have hint : IsIntegral A (w725268 M f) := by
    refine isIntegral_of_smul_mem_submodule (Submodule.span A (s : Set (w034115 g))) ?_
      (Submodule.fg_span s.finite_toSet) _ fun n hn => ?_
    · intro h
      have h1 : (1 : w034115 g) ∈ (w666587 g M : Set (w034115 g)) := (w666587 g M).one_mem
      rw [hs, h] at h1
      exact one_ne_zero ((Submodule.mem_bot A).mp h1)
    · have hn' : n ∈ (w666587 g M : Set (w034115 g)) := by rw [hs]; exact hn
      rw [← SetLike.mem_coe, ← hs, smul_eq_mul]
      exact (w666587 g M).mul_mem (w616626                  M f) hn'
  obtain ⟨p, w527694, hp⟩ := hint
  have hrep : ∀ i, ∃ P : MvPolynomial (w935068 g M) ℚ,
      aeval (w252331 M) P = ((p.coeff i : A) : w034115 g) := by
    intro i
    have h : ((p.coeff i : A) : w034115 g) ∈ Algebra.adjoin ℚ (Set.range (w252331 (g := g) M)) :=
      (p.coeff i).2
    rw [Algebra.adjoin_range_eq_range_aeval] at h
    obtain ⟨P, hP⟩ := h
    exact ⟨P, hP⟩
  choose P hP using hrep
  set n := p.natDegree with hn
  set d := w277345 g with hd
  let P' : ℕ → MvPolynomial (w935068 g M) ℚ := fun i => if i = n then 1 else P i
  have hP' : ∀ i, aeval (w252331 M) (P' i) = ((p.coeff i : A) : w034115 g) := by
    intro i
    by_cases hi : i = n
    · rw [hi]
      show aeval (w252331 M) (if n = n then 1 else P n) = _
      simp only [↓reduceIte, map_one]
      rw [hn, w527694.coeff_natDegree, OneMemClass.coe_one]
    · simp only [P', hi, ↓reduceIte, hP]
  set q : Polynomial (MvPolynomial (w935068 g M) ℚ) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (homogeneousComponent (d * (n - i)) (P' i)) with w072005
  have hq : ∀ j, q.coeff j =
      if j ∈ Finset.range (n + 1) then homogeneousComponent (d * (n - j)) (P' j) else 0 := by
    intro j
    rw [w072005, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have w516914 : q.coeff n = 1 := by
    rw [hq]
    simp [P']
  have w083233 : q.natDegree = n := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [w516914]; exact one_ne_zero)
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hq]
    simp only [Finset.mem_range, ite_eq_right_iff]
    intro h
    omega
  refine ⟨q, ?_, fun j => ?_, fun τ hτ => ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff, w083233, w516914]
  · rw [hq, w083233]
    split_ifs
    · exact homogeneousComponent_isHomogeneous _ _
    · exact isHomogeneous_zero _ _ _
  · set v := w667951 M τ
    set J := w593078 M τ f
    let Φ : MvPolynomial (w935068 g M) ℚ → Polynomial ℂ :=
      fun Q => aeval (fun a => Polynomial.C (v a) * Polynomial.X) Q
    have hR : ∑ i ∈ Finset.range (n + 1), Φ (P' i) * (Polynomial.C J * Polynomial.X ^ d) ^ i = 0 := by
      refine Polynomial.funext fun t => ?_
      obtain ⟨x, w972444, hxt⟩ := w959643 hτ t
      have h0 := congrArg (w999892.v080867 x) hp
      rw [Polynomial.eval₂_eq_sum_range, map_sum, map_zero] at h0
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_mul, w095801, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]
      have h1 := w141135 (P' i) x
      rw [w972444, hxt, hP'] at h1
      have h2 := w629404 M f x
      rw [w972444, hxt] at h2
      change _ = (((p.coeff i : A) : w034115 g)).1 x * ((w725268 M f).1 x) ^ i
      rw [h1, h2, mul_comm (t ^ d)]
    have hc := congrArg (fun r : Polynomial ℂ => r.coeff (d * n)) hR
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    rw [Polynomial.eval_map, Polynomial.eval₂_finsetSum, ← hc]
    refine Finset.sum_congr rfl fun i hi => ?_
    have w660186 : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Polynomial.eval₂_monomial, mul_pow, ← Polynomial.C_pow, ← pow_mul, ← mul_assoc,
      Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, ← mul_tsub, w966711]
    simp only [Nat.mul_le_mul_left d w660186, ↓reduceIte]
    rfl

theorem w428090 {g M : ℕ} (hfin : w399623 g M) : w306282 g M := by
  obtain ⟨s, hs⟩ := hfin
  exact v276569.w519732 fun f => w437192 hs f

theorem w049255 (hf : w577392) : v276569.w863826 := by
  intro g _
  obtain ⟨M₁, hM₁⟩ := hf g
  refine ⟨4 * (M₁ + 1), by positivity, fun M hM hdvd f => ?_⟩
  have w627551 : 4 ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hle : M₁ ≤ M := (by omega : M₁ ≤ 4 * (M₁ + 1)).trans (Nat.le_of_dvd hM hdvd)
  obtain ⟨s, hs⟩ := (hM₁ M hM hle w627551).1
  exact w437192 hs f

theorem w085417 (hf : w577392) : w451552 :=
  v276569.w124220 (w049255 hf)

end w439130.w611278
