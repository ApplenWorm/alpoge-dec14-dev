module
public import P.M53012

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {k : Type} [Field k]

private theorem w288718 {R : Type} [CommRing R] (u : R[X][Y]) (i j : ℕ) :
    ((Bivariate.swap u).coeff i).coeff j = (u.coeff j).coeff i := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, coeff_add, ha, hb]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private theorem w049544 (u : k[X][Y]) (m : ℕ) :
    (Bivariate.swap u).natDegree ≤ m ↔ ∀ j, (u.coeff j).natDegree ≤ m := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j i hi
    rw [← w288718, h i hi, coeff_zero]
  · intro h i hi
    ext j
    rw [w288718, h j i hi, coeff_zero]

private theorem w223099 {u : k[X][Y]} (hu : u ≠ 0) : Bivariate.swap u ≠ 0 := by
  rwa [Ne, AddEquivClass.map_eq_zero_iff]

private theorem w216658 {n : ℕ} {G A B : k[X][Y]} (h : G = A * B) (hG : G ≠ 0)
    (hX : ∀ j, (G.coeff j).natDegree ≤ n) (j : ℕ) : (A.coeff j).natDegree ≤ n := by
  have hA : A ≠ 0 := by rintro rfl; exact hG (by rw [h, zero_mul])
  have hB : B ≠ 0 := by rintro rfl; exact hG (by rw [h, mul_zero])
  rw [← w049544] at hX
  revert j
  rw [← w049544]
  rw [h, map_mul, natDegree_mul (w223099 hA) (w223099 hB)] at hX
  omega

private theorem w963527 {m : ℕ} {A : k[X][Y]} (h : ∀ j, (A.coeff j).natDegree ≤ m)
    (j : ℕ) : ((derivative A).coeff j).natDegree ≤ m := by
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((j : k[X]) + 1).natDegree = 0 := by exact_mod_cast natDegree_natCast (R := k) (j + 1)
  rw [this, add_zero]
  exact h _

private theorem w886948 {G A : k[X][Y]} (hm : G.Monic) (hA : A ∣ G) (hu : ¬IsUnit A) :
    1 ≤ A.natDegree := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  apply hu
  have hl := hm.isUnit_leadingCoeff_of_dvd hA
  rw [leadingCoeff, h0] at hl
  rw [eq_C_of_natDegree_eq_zero h0]
  exact hl.map C

theorem w570697 {n : ℕ} {G : k[X][Y]} (hm : G.Monic) (hn : G.natDegree = n) (w143865 : 0 < n)
    (hX : ∀ j, (G.coeff j).natDegree ≤ n) (hchar : ∀ i : ℕ, 0 < i → i ≤ n → (i : k) ≠ 0)
    (w441061 : ∀ u : k[X][Y], u.natDegree + 2 ≤ n → (∀ j, (u.coeff j).natDegree ≤ n) →
      G ∣ w134753 G (derivative G) u → u = 0) : Irreducible G := by
  have w736210 : G ≠ 0 := hm.ne_zero
  have w690464 : ¬IsUnit G := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    omega
  by_contra hirr
  obtain ⟨A, w286625, B, hAB⟩ := WfDvdMonoid.exists_irreducible_factor w690464 w736210
  have w671926 : A ≠ 0 := w286625.ne_zero
  have hB0 : B ≠ 0 := by rintro rfl; exact w736210 (by rw [hAB, mul_zero])
  have hn1 : 1 ≤ A.natDegree := w886948 hm ⟨B, hAB⟩ w286625.not_isUnit
  have w795580 : n = A.natDegree + B.natDegree := by rw [← hn, hAB, natDegree_mul w671926 hB0]
  by_cases w157548 : A ∣ B
  ·
    obtain ⟨Q, rfl⟩ := w157548
    have w307765 : Q ≠ 0 := by rintro rfl; exact hB0 (mul_zero A)
    have w308868 : Q.natDegree + 2 ≤ n := by rw [natDegree_mul w671926 w307765] at w795580; omega
    have w216735 := w216658 (show G = Q * (A * A) by rw [hAB]; ring) w736210 hX
    refine w307765 (w441061 Q w308868 w216735 ⟨A ^ 2 * (w295056 Q * derivative (derivative Q) -
        derivative Q * w295056 (derivative Q)) + A * Q * (2 * w295056 A * derivative (derivative Q) -
        2 * derivative A * w295056 (derivative Q) - 2 * w295056 (derivative A) * derivative Q +
        2 * derivative (derivative A) * w295056 Q) + A * (-4 * w295056 A * derivative Q ^ 2 +
        4 * derivative A * w295056 Q * derivative Q) + Q ^ 2 * (4 * w295056 A * derivative (derivative A) -
        4 * derivative A * w295056 (derivative A)) + Q * (-2 * w295056 A * derivative A * derivative Q +
        2 * derivative A ^ 2 * w295056 Q), ?_⟩)
    rw [hAB]
    simp only [w134753, w076590, derivative_mul, derivative_add, w897998, w631922]
    ring
  ·
    have w955620 : ¬IsUnit B := fun h => hirr (hAB ▸ (irreducible_mul_isUnit h).mpr w286625)
    have hn2 : 1 ≤ B.natDegree := w886948 hm ⟨A, by rw [hAB, mul_comm]⟩ w955620
    set n1 := A.natDegree with w919288
    set w570428 := B.natDegree with w035430
    obtain ⟨m, hmn⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    set u0 : k[X][Y] := C (w570428 : k[X]) * (derivative A * B) - C (n1 : k[X]) * (A * derivative B) with hu0
    have w970366 : (derivative A).coeff (n1 - 1) = A.leadingCoeff * (n1 : k[X]) := by
      rw [coeff_derivative, Nat.sub_add_cancel hn1, ← Nat.cast_add_one, Nat.sub_add_cancel hn1]
      rfl
    have w536415 : (derivative B).coeff (w570428 - 1) = B.leadingCoeff * (w570428 : k[X]) := by
      rw [coeff_derivative, Nat.sub_add_cancel hn2, ← Nat.cast_add_one, Nat.sub_add_cancel hn2]
      rfl
    have w143579 := natDegree_derivative_le A
    have w600512 := natDegree_derivative_le B
    have hdu : (derivative A * B).natDegree ≤ m + 1 := natDegree_mul_le.trans (by omega)
    have w672845 : (A * derivative B).natDegree ≤ m + 1 := natDegree_mul_le.trans (by omega)
    have w017296 : u0.natDegree + 2 ≤ n := by
      suffices u0.natDegree ≤ m by omega
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hu0, coeff_sub, coeff_C_mul, coeff_C_mul]
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
      · have hcu : (derivative A * B).coeff N = (derivative A).coeff (n1 - 1) * B.coeff w570428 := by
          rw [show N = n1 - 1 + w570428 by omega]
          exact coeff_mul_add_eq_of_natDegree_le w143579 le_rfl
        have w144612 : (A * derivative B).coeff N = A.coeff n1 * (derivative B).coeff (w570428 - 1) := by
          rw [show N = n1 + (w570428 - 1) by omega]
          exact coeff_mul_add_eq_of_natDegree_le le_rfl w600512
        rw [hcu, w144612, w970366, w536415]
        simp only [leadingCoeff]
        ring
      · rw [coeff_eq_zero_of_natDegree_lt (hdu.trans_lt h), coeff_eq_zero_of_natDegree_lt (w672845.trans_lt h)]
        ring
    have w815779 : ∀ j, (u0.coeff j).natDegree ≤ n := by
      rw [← w049544]
      have w391614 := (w049544 G n).mpr hX
      rw [hAB, map_mul, natDegree_mul (w223099 w671926) (w223099 hB0)] at w391614
      have hsA := (w049544 _ _).mpr
        (w963527 ((w049544 A _).mp le_rfl))
      have hsB := (w049544 _ _).mpr
        (w963527 ((w049544 B _).mp le_rfl))
      have key : ∀ (c : ℕ) (p q : k[X][Y]), (Bivariate.swap (C (c : k[X]) * (p * q))).natDegree ≤
          (Bivariate.swap p).natDegree + (Bivariate.swap q).natDegree := by
        intro c p q
        rw [map_mul, map_mul, Bivariate.swap_C, Polynomial.map_natCast]
        refine natDegree_mul_le.trans ?_
        rw [natDegree_natCast, zero_add]
        exact natDegree_mul_le
      rw [hu0, map_sub]
      exact (natDegree_sub_le _ _).trans (max_le ((key _ _ _).trans (by omega)) ((key _ _ _).trans (by omega)))
    have hW : G ∣ w134753 G (derivative G) u0 := by
      refine ⟨(C (n1 : k[X]) + C (w570428 : k[X])) * (A * derivative A * w295056 B * derivative (derivative B) -
        A * derivative A * derivative B * w295056 (derivative B) +
        A * w295056 (derivative A) * derivative B ^ 2 -
        A * derivative (derivative A) * w295056 B * derivative B +
        w295056 A * derivative A * B * derivative (derivative B) -
        2 * w295056 A * derivative A * derivative B ^ 2 -
        w295056 A * derivative (derivative A) * B * derivative B -
        derivative A ^ 2 * B * w295056 (derivative B) + 2 * derivative A ^ 2 * w295056 B * derivative B +
        derivative A * w295056 (derivative A) * B * derivative B), ?_⟩
      rw [hu0, hAB]
      simp only [w134753, w076590, derivative_mul, derivative_add, derivative_sub, derivative_C,
        w897998, w631922, w877170, w620918, derivative_natCast, C_0]
      ring
    have h0 := w441061 u0 w017296 w815779 hW
    rw [hu0, sub_eq_zero] at h0
    have hdvd : A ∣ C (w570428 : k[X]) * (derivative A * B) := by
      rw [h0]
      exact ⟨C (n1 : k[X]) * derivative B, by ring⟩
    have hcast : ∀ i : ℕ, 0 < i → i ≤ n → (i : k[X]) ≠ 0 := fun i hi w660186 => by
      rw [← map_natCast C i]
      exact C_ne_zero.mpr (hchar i hi w660186)
    have hunit : IsUnit (C (w570428 : k[X]) : k[X][Y]) := by
      rw [← map_natCast C w570428]
      exact isUnit_C.mpr (isUnit_C.mpr (hchar w570428 (by omega) (by omega)).isUnit)
    rcases w286625.prime.dvd_or_dvd hdvd with h | h
    · exact w286625.not_isUnit (isUnit_of_dvd_unit h hunit)
    rcases w286625.prime.dvd_or_dvd h with h | h
    · have w889664 : derivative A ≠ 0 := by
        intro h'
        rw [h', coeff_zero] at w970366
        exact mul_ne_zero (leadingCoeff_ne_zero.mpr w671926) (hcast n1 (by omega) (by omega)) w970366.symm
      have h1 := natDegree_le_of_dvd h w889664
      have h2 := natDegree_derivative_lt (p := A) (by omega)
      omega
    · exact w157548 h

end w439130.w250134
