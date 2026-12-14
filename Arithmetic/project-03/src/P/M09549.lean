module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w041815 {R : Type*} [CommRing R] (a b δ : ℕ) (f : MvPolynomial (Fin 2) R)
    (hf : f.IsWeightedHomogeneous (w439130.v447140.wt a b) δ) :
    (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 f + (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 f =
      (δ : MvPolynomial (Fin 2) R) * f := by
  have key : ∀ m ∈ f.support,
      (a : MvPolynomial (Fin 2) R) * X 0 * pderiv 0 (monomial m (f.coeff m)) +
        (b : MvPolynomial (Fin 2) R) * X 1 * pderiv 1 (monomial m (f.coeff m)) =
      (δ : MvPolynomial (Fin 2) R) * monomial m (f.coeff m) := by
    intro m hm
    have hw : Finsupp.weight (w439130.v447140.wt a b) m = δ := hf (mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
    simp only [w439130.v447140.wt, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hw
    rw [mul_assoc, mul_assoc, X_mul_pderiv_monomial, X_mul_pderiv_monomial, nsmul_eq_mul, nsmul_eq_mul, ← hw]
    push_cast
    ring
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl key

theorem w403090 (p : ℕ) [Fact p.Prime] (a b δ : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ)
    (hΨ : IsWeightedHomogeneous (w439130.v447140.wt a b) Ψ δ) :
    (a : w669257 p) * X 0 ^ p * pderiv 0 (w454857 p Ψ) ^ p + (b : w669257 p) * X 1 ^ p * pderiv 1 (w454857 p Ψ) ^ p =
      (δ : w669257 p) * w454857 p Ψ ^ p := by
  haveI : CharP (w646443 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (w646443 p)).injective p
  haveI : CharP (w669257 p) p := charP_of_injective_algebraMap (algebraMap (w646443 p) (w669257 p)).injective p
  have hn : ∀ n : ℕ, (n : w669257 p) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hf : (w454857 p Ψ).IsWeightedHomogeneous (w439130.v447140.wt a b) δ := by
    intro d hd
    apply hΨ
    intro h0
    apply hd
    rw [w454857, coeff_map, h0, map_zero]
  calc (a : w669257 p) * X 0 ^ p * pderiv 0 (w454857 p Ψ) ^ p + (b : w669257 p) * X 1 ^ p * pderiv 1 (w454857 p Ψ) ^ p
      = ((a : w669257 p) * X 0 * pderiv 0 (w454857 p Ψ) + (b : w669257 p) * X 1 * pderiv 1 (w454857 p Ψ)) ^ p := by
        rw [add_pow_char, mul_pow, mul_pow, mul_pow, mul_pow, hn, hn]
    _ = ((δ : w669257 p) * w454857 p Ψ) ^ p := by rw [w041815 a b δ _ hf]
    _ = (δ : w669257 p) * w454857 p Ψ ^ p := by rw [mul_pow, hn]

theorem w776824 (p : ℕ) [Fact p.Prime] (i : Fin 2) : lo p (X i) = X (w321856 i 0) := by
  simp [lo]

theorem w465300 (w675157 : w474073) (w078650 : w138148) : w118111 := by
  intro p _ a b δ Ψ hΨ
  have hE := congrArg (lo p) (w403090 p a b δ Ψ hΨ)
  simp only [map_add, map_mul, map_pow, map_natCast, w776824] at hE
  rw [w078650 p Ψ, w675157 p Ψ]
  simp only [v602423, w603970, w989800, w847231, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_neg, Polynomial.eval₂_pow, Polynomial.eval₂_natCast, Polynomial.eval₂_C, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_mul, map_pow, map_natCast, w776824]
  constructor
  · linear_combination (-(X (w321856 1 1) : v129527 (w646443 p) w184290)) * hE
  · linear_combination (-(X (w321856 0 1) : v129527 (w646443 p) w184290)) * hE

end w439130.v447140.w851393
