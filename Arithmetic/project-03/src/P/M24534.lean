module
public import P.M53251
public import Q.M18194

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open MvPolynomial w548559.w204929

private theorem w173535 (a b : ℕ) (u : Fin 2 →₀ ℕ) :
    Finsupp.weight (w439130.v447140.wt a b) u = u 0 * a + u 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Fin.sum_univ_two, w439130.v447140.wt]

private theorem w354750 {σ K : Type*} [Field K] {w : σ → ℕ}
    {P Q : MvPolynomial σ K} {n : ℕ} (h : (P * Q).IsWeightedHomogeneous w n) (h0 : P * Q ≠ 0) :
    ∃ k, P.IsWeightedHomogeneous w k := by
  classical
  have hP : P ≠ 0 := left_ne_zero_of_mul h0
  have hQ : Q ≠ 0 := right_ne_zero_of_mul h0
  have w138866 : v246913 w P ≠ 0 := fun e => hP (w869569 e)
  have w500641 : v246913 w Q ≠ 0 := fun e => hQ (w869569 e)
  have w295639 : v246913 w P * v246913 w Q = Polynomial.monomial n (P * Q) := by
    rw [← map_mul]
    refine Polynomial.ext fun j => ?_
    rw [w273238, Polynomial.coeff_monomial]
    split_ifs with hj
    · subst hj
      exact h.weightedHomogeneousComponent_same
    · exact h.weightedHomogeneousComponent_ne j (fun e => hj e.symm)
  have w795580 : (v246913 w P).natDegree + (v246913 w Q).natDegree = n := by
    rw [← Polynomial.natDegree_mul w138866 w500641, w295639, Polynomial.natDegree_monomial, if_neg h0]
  have w592256 : (v246913 w P).natTrailingDegree + (v246913 w Q).natTrailingDegree = n := by
    rw [← Polynomial.natTrailingDegree_mul w138866 w500641, w295639, Polynomial.natTrailingDegree_monomial h0]
  have h1 := Polynomial.natTrailingDegree_le_natDegree (p := v246913 w P)
  have h2 := Polynomial.natTrailingDegree_le_natDegree (p := v246913 w Q)
  refine ⟨(v246913 w P).natDegree, fun d hd => ?_⟩
  have hc : (v246913 w P).coeff (Finsupp.weight w d) ≠ 0 := by
    rw [w273238]
    intro e
    have e' := w548559.w670675 d e
    rw [coeff_weightedHomogeneousComponent, if_pos rfl, w548559.v925346] at e'
    exact hd e'
  have h3 := Polynomial.natTrailingDegree_le_of_ne_zero hc
  have h4 := Polynomial.le_natDegree_of_ne_zero hc
  omega

private theorem w264014 {K : Type*} [CommRing K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {P : MvPolynomial (Fin 2) K} (hP : P.IsWeightedHomogeneous (w439130.v447140.wt a b) 0) :
    P = C (P.coeff 0) := by
  classical
  ext u
  rw [coeff_C]
  split_ifs with hu
  · rw [hu]
  · by_contra w713276
    have hw := hP w713276
    rw [w173535] at hw
    have h0 : u 0 = 0 := by
      rcases Nat.eq_zero_or_pos (u 0) with h | h
      · exact h
      · have := Nat.mul_pos h ha
        omega
    have h1 : u 1 = 0 := by
      rcases Nat.eq_zero_or_pos (u 1) with h | h
      · exact h
      · have := Nat.mul_pos h hb
        omega
    exact hu (Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [h0], by simp [h1]⟩))

private theorem w518747 {K : Type*} [CommRing K] (x : Fin 2 → ℤ) (P : MvPolynomial (Fin 2) ℤ) :
    eval (fun i => (x i : K)) (map (Int.castRingHom K) P) = ((eval x P : ℤ) : K) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem w314833 : w137002 := by
  intro p _ a b δ Φ x hD _ _ hx
  classical
  have ha : 0 < a := hD.pos
  have hb : 0 < b := lt_of_lt_of_le hD.pos hD.le
  have hxK : ((x 0 : w646443 p) * (x 1 : w646443 p)) * ((eval x Φ : ℤ) : w646443 p) ≠ 0 := by
    intro h0
    apply hx
    rw [← CharP.intCast_eq_zero_iff (w646443 p) p]
    push_cast
    exact h0
  have w721737 := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 hxK).1
  have w609280 := (mul_ne_zero_iff.1 hxK).2
  have c1 : ((x 1 : w646443 p)) ^ a ≠ 0 := pow_ne_zero _ w721737.2
  have c2 : ((x 0 : w646443 p)) ^ b ≠ 0 := pow_ne_zero _ w721737.1
  obtain ⟨L, w842274⟩ : ∃ L, L = w454857 p (w652651 a b x) := ⟨_, rfl⟩
  rw [← w842274]
  have hL : L = C ((x 1 : w646443 p) ^ a) * X 0 ^ b - C ((x 0 : w646443 p) ^ b) * X 1 ^ a := by
    rw [w842274]
    first
      | (simp only [w454857, w652651, map_sub, map_mul, map_pow, map_C, map_X, eq_intCast]; done)
      | simp [w454857, w652651]
  have w713276 : (Finsupp.single (1 : Fin 2) a) ≠ Finsupp.single 0 b := by
    intro h
    have := congrArg (fun f => f 0) h
    simp at this
    omega
  have hcoeff : ∀ u, L.coeff u =
      (x 1 : w646443 p) ^ a * (if Finsupp.single 0 b = u then 1 else 0) -
        (x 0 : w646443 p) ^ b * (if Finsupp.single 1 a = u then 1 else 0) := by
    intro u
    rw [hL, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  have hcb : L.coeff (Finsupp.single 0 b) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg w713276]
    simpa using c1
  have hca : L.coeff (Finsupp.single 1 a) ≠ 0 := by
    rw [hcoeff, if_pos rfl, if_neg (Ne.symm w713276)]
    simpa using c2
  have w109938 : L.IsWeightedHomogeneous (w439130.v447140.wt a b) (a * b) := by
    intro u hu
    rw [hcoeff] at hu
    by_cases h1 : Finsupp.single 0 b = u
    · subst h1
      rw [w173535]
      simp
      ring
    · by_cases h2 : Finsupp.single 1 a = u
      · subst h2
        rw [w173535]
        simp
      · rw [if_neg h1, if_neg h2] at hu
        simp at hu
  have w904915 : eval (fun i => (x i : w646443 p)) L = 0 := by
    rw [hL]
    simp only [map_sub, map_mul, map_pow, eval_C, eval_X]
    ring
  have w262360 : L ≠ 0 := by
    intro h
    rw [h, w548559.v925346] at hcb
    exact hcb rfl
  intro d w718289 w302217
  obtain ⟨e, he⟩ := w718289
  have w486942 : d * e ≠ 0 := he ▸ w262360
  have hiso : (d * e).IsWeightedHomogeneous (w439130.v447140.wt a b) (a * b) := he ▸ w109938
  obtain ⟨k, hk⟩ := w354750 hiso w486942
  obtain ⟨k', hk'⟩ := w354750 (P := e) (Q := d)
    (by rw [mul_comm]; exact hiso) (by rw [mul_comm]; exact w486942)
  have hsum : k + k' = a * b := by
    obtain ⟨u, hu⟩ := MvPolynomial.ne_zero_iff.1 w486942
    rw [← (hk.mul hk') hu, hiso hu]
  have w787745 : (d * e).coeff (Finsupp.single 0 b) ≠ 0 := he ▸ hcb
  rw [coeff_mul] at w787745
  obtain ⟨q, hq, w076740⟩ := Finset.exists_ne_zero_of_sum_ne_zero w787745
  have w094685 : q.1 1 = 0 ∧ q.2 1 = 0 := by
    have hq' : q.1 + q.2 = Finsupp.single 0 b := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hq | exact Finset.mem_antidiagonal.1 hq | simpa using hq
    have := congrArg (fun f => f 1) hq'
    simp at this
    omega
  have hak : a ∣ k := ⟨q.1 0, by
    have hw := hk (left_ne_zero_of_mul w076740)
    rw [w173535, w094685.1] at hw
    rw [← hw]
    ring⟩
  have w633556 : a ∣ k' := ⟨q.2 0, by
    have hw := hk' (right_ne_zero_of_mul w076740)
    rw [w173535, w094685.2] at hw
    rw [← hw]
    ring⟩
  have w466561 : (d * e).coeff (Finsupp.single 1 a) ≠ 0 := he ▸ hca
  rw [coeff_mul] at w466561
  obtain ⟨r, hr, w421475⟩ := Finset.exists_ne_zero_of_sum_ne_zero w466561
  have hr0 : r.1 0 = 0 ∧ r.2 0 = 0 := by
    have hr' : r.1 + r.2 = Finsupp.single 1 a := by
      first | exact Finset.HasAntidiagonal.mem_antidiagonal.1 hr | exact Finset.mem_antidiagonal.1 hr | simpa using hr
    have := congrArg (fun f => f 0) hr'
    simp at this
    omega
  have w051119 : b ∣ k := ⟨r.1 1, by
    have hw := hk (left_ne_zero_of_mul w421475)
    rw [w173535, hr0.1] at hw
    rw [← hw]
    ring⟩
  have w130414 : b ∣ k' := ⟨r.2 1, by
    have hw := hk' (right_ne_zero_of_mul w421475)
    rw [w173535, hr0.2] at hw
    rw [← hw]
    ring⟩
  obtain ⟨i, hi⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.w073250 hak w051119
  obtain ⟨j, hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hD.w073250 w633556 w130414
  have hpos : 0 < a * b := Nat.mul_pos ha hb
  have hij : i + j = 1 := by
    have h' : a * b * (i + j) = a * b * 1 := by rw [mul_add, ← hi, ← hj, hsum, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hpos h'
  have w579870 : d ≠ 0 := left_ne_zero_of_mul w486942
  have he0 : e ≠ 0 := right_ne_zero_of_mul w486942
  rcases Nat.eq_zero_or_pos i with w802658 | w802658
  ·
    have w532320 : k = 0 := by rw [hi, w802658, mul_zero]
    rw [w532320] at hk
    have w385885 := w264014 ha hb hk
    have hc : d.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at w385885
      exact w579870 w385885
    rw [w385885]
    exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.2 hc)
  ·
    exfalso
    have w532320 : k' = 0 := by
      have : j = 0 := by omega
      rw [hj, this, mul_zero]
    rw [w532320] at hk'
    have heC := w264014 ha hb hk'
    have hc : e.coeff 0 ≠ 0 := by
      intro h
      rw [h, C_0] at heC
      exact he0 heC
    have w267732 : eval (fun i => (x i : w646443 p)) d = 0 := by
      have h' := w904915
      rw [he, map_mul, heC, eval_C] at h'
      exact (mul_eq_zero.1 h').resolve_right hc
    obtain ⟨g, hg⟩ := w302217
    have h' := congrArg (eval (fun i => (x i : w646443 p))) hg
    rw [map_mul, w267732, zero_mul, w454857, w518747] at h'
    exact w609280 h'

end w439130.v447140.w851393
