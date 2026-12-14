import P.M11120
import P.M32220

namespace w439130.w902588.w647378.w001147

open w439130.w902588 Polynomial

theorem w799700 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    (hL : w325526) (P : w877358 k F) (t : F) (n : ℕ) (hn : 1 ≤ n) (hP : P.v121985 t = -n)
    (hreg : ∀ Q : w877358 k F, Q ≠ P → Q.v494659 0 t) : (v964276 k t).w438562 = n := by
  have ht : t ≠ 0 := by
    rintro rfl
    rw [w877358.v511322] at hP
    omega
  unfold v211053.w438562
  rw [Finsupp.sum_eq_single P]
  · rw [v432712 hL.w907986 ht, hP]
    omega
  · intro Q _ hQ
    rw [v432712 hL.w907986 ht]
    have := (hreg Q hQ).resolve_left ht
    omega
  · intro _
    simp

private theorem w231668 {a b : ℕ} (ha : 1 ≤ a) (hab : a.Coprime b) {p : ℕ × ℕ}
    (hp : p ∈ w647378.v746011 a b) (w713276 : p ≠ (b, 0)) : a * p.1 + b * p.2 < a * b := by
  simp only [w647378.v746011, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  obtain ⟨⟨_, hj⟩, hle⟩ := hp
  refine lt_of_le_of_ne hle fun heq => w713276 ?_
  have hdvd : a ∣ p.2 * b := by
    refine ⟨b - p.1, ?_⟩
    rw [Nat.mul_sub, ← heq, Nat.add_sub_cancel_left, mul_comm]
  have hj0 : p.2 = 0 := by
    by_contra h0
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (hab.dvd_of_dvd_mul_right hdvd)) (by omega)
  rw [hj0, mul_zero, add_zero] at heq
  have hi : p.1 = b := Nat.eq_of_mul_eq_mul_left (by omega) heq
  exact Prod.ext hi hj0

theorem w709043 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    (hL : w325526) {a b : ℕ} {c : ℕ × ℕ → k} {x y : F} {P : w877358 k F}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a.Coprime b) (hIs : w647378.w486150 F a b c x y P) :
    c (b, 0) ≠ 0 := by
  intro h0
  have hx0 : x ≠ 0 := by
    intro hx
    have := hIs.pole.1
    rw [hx, w877358.v511322] at this
    omega
  have hy0 : y ≠ 0 := by
    intro hy
    have := hIs.pole.2
    rw [hy, w877358.v511322] at this
    omega
  have heq : y ^ a + ∑ p ∈ w647378.v746011 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0 := by
    have := hIs.eq
    simpa only [w647378.w284285, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] using this
  have hS : P.v494659 (1 - ((a * b : ℕ) : ℤ))
      (∑ p ∈ w647378.v746011 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) := by
    refine P.w479887 hL.w252861 _ _ _ fun p hp => ?_
    by_cases hp0 : p = (b, 0)
    · subst hp0
      exact Or.inl (by simp [h0])
    have hlt := w231668 (by omega) hab hp hp0
    have hxp : P.v494659 ((p.1 : ℤ) * -a) (x ^ p.1) :=
      Or.inr (le_of_eq (by rw [P.v182947 hL.w633397 hx0, hIs.pole.1]))
    have hyp : P.v494659 ((p.2 : ℤ) * -b) (y ^ p.2) :=
      Or.inr (le_of_eq (by rw [P.v182947 hL.w633397 hy0, hIs.pole.2]))
    refine P.w826404 ?_ (P.w058150 hL.w633397 (P.w058150 hL.w633397 (P.w133803 hL.w041664 _) hxp) hyp)
    have : ((a * p.1 + b * p.2 + 1 : ℕ) : ℤ) ≤ ((a * b : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this ⊢
    nlinarith
  have hya : P.v121985 (y ^ a) = (a : ℤ) * -b := by rw [P.v182947 hL.w633397 hy0, hIs.pole.2]
  have hneg : y ^ a = -∑ p ∈ w647378.v746011 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 :=
    eq_neg_of_add_eq_zero_left heq
  have w901280 : (∑ p ∈ w647378.v746011 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2) ≠ 0 := by
    intro hz
    rw [hz, neg_zero] at hneg
    exact pow_ne_zero a hy0 hneg
  have h1 := hS.resolve_left w901280
  rw [← P.v755959 hL.w633397, ← hneg, hya] at h1
  push_cast at h1
  nlinarith

theorem w672467 {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) :
    (w443233 1 (w647378.w284285 a b c)).Monic ∧ (w443233 1 (w647378.w284285 a b c)).natDegree = a := by
  have w354342 : w443233 1 (w647378.w284285 a b c) =
      X ^ a + ∑ p ∈ w647378.v746011 a b, C (C (c p) * X ^ p.1) * X ^ p.2 := by
    simp [w443233, w647378.w284285, Polynomial.algebraMap_apply, C_mul, C_pow]
  have w795580 : (∑ p ∈ w647378.v746011 a b, C (C (c p) * X ^ p.1) * X ^ p.2).degree < (a : WithBot ℕ) := by
    rw [← mem_degreeLT]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [mem_degreeLT]
    simp only [w647378.v746011, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hp.1.2)
  rw [w354342]
  refine ⟨monic_X_pow_add w795580, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem w850187 {k : Type} [Field k] {a b : ℕ} (c : ℕ × ℕ → k) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : c (b, 0) ≠ 0) :
    (w443233 0 (MvPolynomial.C (c (b, 0))⁻¹ * w647378.w284285 a b c)).Monic ∧
      (w443233 0 (MvPolynomial.C (c (b, 0))⁻¹ * w647378.w284285 a b c)).natDegree = b := by
  have hmem : ((b, 0) : ℕ × ℕ) ∈ w647378.v746011 a b := by
    simp only [w647378.v746011, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  set R : (Polynomial k)[X] := C X ^ a + ∑ p ∈ (w647378.v746011 a b).erase (b, 0),
    C (C (c p)) * X ^ p.1 * C X ^ p.2 with hR
  have w354342 : w443233 0 (MvPolynomial.C (c (b, 0))⁻¹ * w647378.w284285 a b c) =
      X ^ b + C (C (c (b, 0))⁻¹) * R := by
    have h1 : w443233 0 (MvPolynomial.C (c (b, 0))⁻¹ * w647378.w284285 a b c) =
        C (C (c (b, 0))⁻¹) * (C X ^ a + ∑ p ∈ w647378.v746011 a b,
          C (C (c p)) * X ^ p.1 * C X ^ p.2) := by
      simp [w443233, w647378.w284285, Polynomial.algebraMap_apply]
    have w491196 : C (C (c (b, 0))⁻¹) * C (C (c (b, 0))) = (1 : (Polynomial k)[X]) := by
      rw [← C_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, C_1]
    rw [h1, ← Finset.add_sum_erase _ _ hmem, hR]
    linear_combination (X : (Polynomial k)[X]) ^ b * w491196
  have w914978 : R.degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, hR]
    refine add_mem ?_ (Submodule.sum_mem _ fun p hp => ?_)
    · rw [mem_degreeLT, ← C_pow]
      exact (degree_C_le).trans_lt (by exact_mod_cast hb)
    · rw [mem_degreeLT, mul_right_comm, ← C_pow, ← C_mul]
      have w713276 := Finset.ne_of_mem_erase hp
      have hp' := Finset.mem_of_mem_erase hp
      simp only [w647378.v746011, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp'
      have hi : p.1 < b := by
        obtain ⟨⟨hi, _⟩, hle⟩ := hp'
        by_contra w112245
        have hpb : p.1 = b := by omega
        have hj : p.2 = 0 := by
          rw [hpb] at hle
          by_contra hj
          have : b ≤ b * p.2 := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hj)
          nlinarith
        exact w713276 (Prod.ext hpb hj)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hi)
  have w784561 : (C (C (c (b, 0))⁻¹) * R).degree < (b : WithBot ℕ) := by
    rw [← mem_degreeLT, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (mem_degreeLT.mpr w914978)
  rw [w354342]
  refine ⟨monic_X_pow_add w784561, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

end w439130.w902588.w647378.w001147
