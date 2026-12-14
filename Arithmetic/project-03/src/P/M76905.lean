module
public import P.M29027

@[expose] public section

noncomputable section
namespace w439130.w250134
variable {p : ℕ} [Fact p.Prime] {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]

open MvPolynomial in
private theorem w936188 (d : Derivation k K K) (v : Fin 2 → K) (q : MvPolynomial (Fin 2) ℤ) :
    d (aeval v q) = ∑ i, aeval v (pderiv i q) * d (v i) := by
  induction q using MvPolynomial.induction_on with
  | C n => simp [Derivation.map_intCast]
  | add q r hq hr => simp [hq, hr, add_mul, Finset.sum_add_distrib]
  | mul_X q i hq =>
    classical
    simp only [map_mul, aeval_X, Derivation.leibniz, hq, smul_eq_mul, pderiv_X, Fin.sum_univ_two]
    fin_cases i <;> simp <;> ring

open MvPolynomial in
private theorem w894359 (i : Fin 2) : pderiv i (v978183 p (X 0 : MvPolynomial (Fin 2) ℤ) (X 1)) =
    X i ^ (p - 1) - (X 0 + X 1) ^ (p - 1) := by
  have hp : (p : MvPolynomial (Fin 2) ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := congrArg (pderiv i) (w219600 (p := p) (X 0 : MvPolynomial (Fin 2) ℤ) (X 1))
  simp only [Derivation.leibniz, Derivation.map_natCast, mul_zero, add_zero, smul_eq_mul, map_sub, map_add,
    Derivation.leibniz_pow, nsmul_eq_mul] at h
  rw [h]
  fin_cases i <;> simp <;> ring

theorem w924375 (d : Derivation k K K) (a b : K) :
    d (v978183 p a b) = a ^ (p - 1) * d a + b ^ (p - 1) * d b - (a + b) ^ (p - 1) * d (a + b) := by
  have h := w339130 (p := p) (MvPolynomial.aeval (R := ℤ) ![a, b]).toRingHom (MvPolynomial.X 0) (MvPolynomial.X 1)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [← h, w936188, Fin.sum_univ_two, w894359, w894359]
  simp only [map_sub, map_pow, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end w439130.w250134
