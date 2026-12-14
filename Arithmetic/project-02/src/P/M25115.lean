module
public import P.M09964

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

private lemma w212259 [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r + 1) :
    (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).Monic ∧
      (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).natDegree = r := by
  have hle : (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).natDegree ≤ r :=
    (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le B).trans (by omega))
  have hc : (C (algebraMap ℚ R ((r + 1 : ℚ)⁻¹)) * derivative B).coeff r = 1 := by
    rw [coeff_C_mul, coeff_derivative, show B.coeff (r + 1) = 1 by rw [← hr]; exact hB,
      one_mul, show ((r : R) + 1) = algebraMap ℚ R (r + 1) by simp, ← map_mul,
      inv_mul_cancel₀ (by positivity), map_one]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one r hle hc,
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact one_ne_zero)⟩

theorem w189845 (r : ℕ) (B : R[X]) : (w106220 r B).Monic :=
  Matrix.charpoly_monic _

theorem w848570 [Nontrivial R] (r : ℕ) (B : R[X]) : (w106220 r B).natDegree = r := by
  rw [w106220, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem w851053 [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) : (w850227 r B).Monic ∧ (w850227 r B).natDegree = r.factorial := by
  induction r generalizing B with
  | zero => simp [w850227]
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih (w189845 r B) (w848570 r B)
    rw [w850227]
    refine ⟨h1.comp hB (by omega), ?_⟩
    rw [natDegree_comp_eq_of_mul_ne_zero (by simp [h1.leadingCoeff, hB.leadingCoeff]), h2, hr,
      Nat.factorial_succ, mul_comm]

theorem w680925 [Nontrivial R] {r : ℕ} {B : R[X]} (hB : B.Monic) (hr : B.natDegree = r + 1)
    (f : R →+* S) : w106220 r (B.map f) = (w106220 r B).map f := by
  rw [w106220, w106220, ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← coeff_map,
    map_modByMonic f (w212259 hB hr).1, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_mul, map_C, derivative_map,
    RingHom.map_rat_algebraMap f]

theorem w317973 [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) : w850227 r (B.map f) = (w850227 r B).map f := by
  induction r generalizing B with
  | zero => simp [w850227]
  | succ r ih =>
    rw [w850227, w850227, w680925 hB hr,
      ih (w189845 r B) (w848570 r B), Polynomial.map_comp]

theorem w042791 [Nontrivial R] [Nontrivial S] {r : ℕ} {B : R[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (f : R →+* S) (i : Fin r) :
    w128588 r (B.map f) i = f (w128588 r B i) := by
  induction r generalizing B with
  | zero => exact i.elim0
  | succ r ih =>
    induction i using Fin.cases with
    | zero =>
      simp only [w128588, Fin.cons_zero]
      rw [w680925 hB hr, w317973 (w189845 r B) (w848570 r B),
        eval_zero_map]
    | succ i =>
      simp only [w128588, Fin.cons_succ]
      rw [w680925 hB hr]
      exact ih (w189845 r B) (w848570 r B) i

end

private lemma w640309 {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]}
    (hB : B.Monic) (hr : B.natDegree = r + 1) {b : k} (hb : (derivative B).eval b = 0) :
    (w106220 r B).eval (B.eval b) = 0 := by
  obtain ⟨hD, w378662⟩ := w212259 hB hr
  rw [w106220, Matrix.eval_charpoly, ← Matrix.exists_vecMul_eq_zero_iff]
  set D := C (algebraMap ℚ k ((r + 1 : ℚ)⁻¹)) * derivative B with w527052
  have w826361 : D.eval b = 0 := by simp [w527052, hb]
  have hD1 : D ≠ 1 := fun h => by simp [h] at w826361
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h =>
    hD1 (eq_one_of_monic_natDegree_zero hD (w378662.trans h))
  refine ⟨fun i => b ^ (i : ℕ), fun h => by simpa using congr_fun h ⟨0, hr0⟩, ?_⟩
  ext j
  have w035530 : ((B * X ^ (j : ℕ)) %ₘ D).eval b = B.eval b * b ^ (j : ℕ) := by
    have h := congr_arg (eval b) (modByMonic_add_div (B * X ^ (j : ℕ)) D)
    rwa [eval_add, eval_mul, w826361, zero_mul, add_zero, eval_mul, eval_pow, eval_X] at h
  have hsum : ∑ i : Fin r, b ^ (i : ℕ) * ((B * X ^ (j : ℕ)) %ₘ D).coeff i =
      B.eval b * b ^ (j : ℕ) := by
    rw [← w035530, eval_eq_sum_range' ((natDegree_modByMonic_lt _ hD hD1).trans_eq w378662),
      ← Fin.sum_univ_eq_sum_range (fun i => ((B * X ^ (j : ℕ)) %ₘ D).coeff i * b ^ i)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Matrix.vecMul_sub, Pi.sub_apply, Matrix.scalar_apply, Matrix.vecMul_diagonal,
    Pi.zero_apply]
  rw [sub_eq_zero, mul_comm]
  exact hsum.symm

theorem w953466 {k : Type} [Field k] [CharZero k] {r : ℕ} {B : k[X]} (hB : B.Monic)
    (hr : B.natDegree = r) (b : k)
    (hb : B.eval b = 0 ∨ (derivative (w850227 r B)).eval b = 0) :
    ∃ i, (w850227 r B).eval b = w128588 r B i := by
  induction r generalizing B b with
  | zero => simp [eq_one_of_monic_natDegree_zero hB hr, w850227] at hb
  | succ r ih =>
    have hS := w189845 r B
    have w612204 := w848570 r B
    rw [w850227, derivative_comp, eval_mul, eval_comp, mul_eq_zero] at hb
    rw [w850227, eval_comp]
    rcases hb with hb | hb | hb
    · exact ⟨0, by simp [w128588, hb]⟩
    · obtain ⟨i, hi⟩ := ih hS w612204 (B.eval b) (Or.inl (w640309 hB hr hb))
      exact ⟨i.succ, by simp [w128588, hi]⟩
    · obtain ⟨i, hi⟩ := ih hS w612204 (B.eval b) (Or.inr hb)
      exact ⟨i.succ, by simp [w128588, hi]⟩

theorem w842553 (r : ℕ) :
    ∃ (p : ℕ → MvPolynomial (Fin r) ℚ) (a : Fin r → MvPolynomial (Fin r) ℚ),
      ∀ (F : Type) [Field F] [CharZero F] (B : F[X]), B.Monic → B.natDegree = r →
        (∀ j, (w850227 r B).coeff j = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (p j)) ∧
          ∀ i, w128588 r B i = MvPolynomial.aeval (fun i : Fin r => B.coeff i) (a i) := by
  set U : (MvPolynomial (Fin r) ℚ)[X] :=
    X ^ r + ∑ i : Fin r, C (MvPolynomial.X i) * X ^ (i : ℕ) with hU
  have w795580 := degree_sum_fin_lt (fun i : Fin r => (MvPolynomial.X i : MvPolynomial (Fin r) ℚ))
  have w295639 : U.Monic := monic_X_pow_add w795580
  have w083233 : U.natDegree = r := by
    rw [hU, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  refine ⟨fun j => (w850227 r U).coeff j, w128588 r U, fun F _ _ B hB hr => ?_⟩
  set f : MvPolynomial (Fin r) ℚ →+* F := (MvPolynomial.aeval (R := ℚ) fun i : Fin r => B.coeff i).toRingHom with hf
  have w428092 : U.map f = B := by
    conv_rhs => rw [hB.as_sum, hr]
    simp [hU, hf, Polynomial.map_sum, ← Fin.sum_univ_eq_sum_range (fun i => C (B.coeff i) * X ^ i)]
  refine ⟨fun j => ?_, fun i => ?_⟩
  · conv_lhs => rw [← w428092]
    rw [w317973 w295639 w083233 f, coeff_map]
    rfl
  · conv_lhs => rw [← w428092]
    rw [w042791 w295639 w083233 f]
    rfl

end w439130.w250134
