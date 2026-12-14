module
public import P.M53251

@[expose] public section

namespace w439130.v447140.w851393

private theorem w962802 {R : Type} [CommRing R] [IsDomain R] {u v : R} (hu : u ≠ 0)
    {D : Polynomial R} (hD : D.comp (Polynomial.C u * Polynomial.X + Polynomial.C v) = 0) : D = 0 := by
  by_contra w713276
  have w795580 : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree = 1 := Polynomial.natDegree_linear hu
  have w745081 : (Polynomial.C u * Polynomial.X + Polynomial.C v).leadingCoeff = u := by
    first
      | exact Polynomial.leadingCoeff_linear hu
      | (rw [Polynomial.leadingCoeff, w795580]; simp)
  have hlc := Polynomial.leadingCoeff_comp (p := D) (q := Polynomial.C u * Polynomial.X + Polynomial.C v)
    (by rw [w795580]; exact one_ne_zero)
  rw [hD, Polynomial.leadingCoeff_zero, w745081] at hlc
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr w713276) (pow_ne_zero _ hu) hlc.symm

private theorem w321384 {R : Type} [CommRing R] [DecompositionMonoid R] {x h y : R} (m : ℕ)
    (hx : IsRelPrime x h) (hd : h ^ m ∣ x * y) : h ^ m ∣ y := by
  have hp : IsRelPrime (h ^ m) x := by
    first
      | exact hx.symm.pow_left
      | exact IsRelPrime.pow_left hx.symm
  first
    | exact hp.dvd_of_dvd_mul_left hd
    | exact hp.dvd_of_dvd_mul_right hd
    | exact hp.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd)
    | exact hp.dvd_of_dvd_mul_right (by rwa [mul_comm] at hd)

theorem w359138 : w586370 := by
  classical
  intro p _ a b r T h u v c Q hu w418712 w431513 hc j hj
  haveI : DecompositionMonoid (w669257 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (w669257 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (w669257 p); exact inferInstance)
  obtain ⟨s, w, n, c', -, hs, w873122, w034466⟩ := w418712
  by_cases hu0 : u = 0
  · have hh : IsUnit h := hu (by rw [hu0]; exact dvd_zero h) dvd_rfl
    exact (hh.pow _).dvd
  have key : (∑ i ∈ Finset.range (T + 1), Polynomial.C (s * c i) * Polynomial.X ^ i -
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (u ^ T * c' i) * Polynomial.X ^ i : w101355 p) = 0 := by
    apply w962802 (v := v) hu0
    simp only [Polynomial.comp, Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hc, ← w034466]
    ring
  have hj' := congrArg (fun P : w101355 p => P.coeff j) key
  simp only [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, Polynomial.coeff_zero] at hj'
  rw [if_pos (Nat.lt_succ_of_le hj), sub_eq_zero] at hj'
  have w157548 : h ^ (r - p * j) ∣ s * c j := by
    rw [hj']
    split_ifs
    · exact Dvd.dvd.mul_left (w873122 j) _
    · exact dvd_zero _
  exact w321384 (r - p * j) hs w157548

end w439130.v447140.w851393
