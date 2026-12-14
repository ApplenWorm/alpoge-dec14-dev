import P.M42161

section

namespace w403962.w820376.w057328
open MvPolynomial w548559 w357961.w560388.w846893

private lemma w273891 {K σ τ : Type} [Field K] (c : MvPolynomial σ K) :
    aeval (fun i => (C (X i) : MvPolynomial τ (MvPolynomial σ K))) c = C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem w887920 : w470453 := by
  classical
  intro p _ K _ ι n e m D q _ hq
  obtain ⟨b, hb⟩ := ne_zero_iff.mp hq
  let Φ : w759676.w330045 K (m + 1) ι →ₐ[K] w759676.w049458 (MvPolynomial (Fin n) K)
      n m :=
    aeval fun v => if h : (v.1.2 : ℕ) = 0 then C (X (e v.1.1)) else
      X (e v.1.1, ⟨v.1.2 - 1, by have h' : v.1.2 < m + 1 := v.2; omega⟩)
  have hsum : ∀ b' : Fin n × Fin m →₀ ℕ,
      Φ (rename (fun i => w614688 m (e.symm i)) (q.coeff b') *
        (∏ i, X (w614688 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (w759676.w272743 p
            i) b')) *
        ∏ v ∈ b'.support, X (w203001 m (e.symm v.1, v.2)) ^ b' v) =
      C (q.coeff b' * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (w759676.w272743 p i) b')) *
          monomial b' 1 := by
    intro b'
    have h1 : Φ (rename (fun i => w614688 m (e.symm i)) (q.coeff b')) = C (q.coeff b') := by
      simp only [Φ, aeval_rename]
      convert w273891 (τ := Fin n × Fin m) (q.coeff b') using 2
      congr 1
      funext i
      change C (X (e (e.symm i))) = C (X i)
      rw [e.apply_symm_apply]
    have h2 : Φ (∏ i, X (w614688 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight
        (w759676.w272743 p i) b')) =
        C (∏ i, X i ^ (D * p ^ m - Finsupp.weight (w759676.w272743 p i) b')) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow]
      congr 1
      simp only [Φ]
      rw [aeval_X]
      simp [w614688]
    have h3 :
        Φ (∏ v ∈ b'.support, X (w203001 m (e.symm v.1, v.2)) ^ b' v) = monomial b' 1 := by
      rw [← prod_X_pow_eq_monomial]
      simp only [Φ, map_prod, map_pow, aeval_X]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [w203001]
    rw [map_mul, map_mul, h1, h2, h3, map_mul]
  intro h0
  have key : (Φ (w124366 p K e m D q)).coeff b =
      q.coeff b * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (w759676.w272743 p i) b) := by
    unfold w124366
    rw [map_sum, coeff_sum, Finset.sum_eq_single b]
    · rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b' _ w713276
      rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h w713276, mul_zero]
    · intro hb'
      exact absurd (mem_support_iff.mpr hb) hb'
  rw [h0, map_zero, v925346] at key
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero i)) key.symm

end w403962.w820376.w057328
