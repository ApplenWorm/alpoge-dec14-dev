module
public import P.M53251

@[expose] public section

noncomputable section
namespace w439130.v447140.w851393
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem w367424 {w : Fin 2 → ℕ} {φ : w669257 p} {δ : ℕ} (c : w646443 p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem w315569 : Prime (X 0 : w669257 p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (w646443 p))
  rw [← finSuccEquiv_X_zero (R := w646443 p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (w646443 p) 1).toMulEquiv).mp h

theorem w900262 (w112323 : w618295) : w406868 := by
  intro p _ a b x ha hb _ w815029 hx
  haveI : DecompositionMonoid (w669257 p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (w669257 p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (w669257 p); exact inferInstance)
  have w791419 : (b : w646443 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (w646443 p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have w683052 : ((x 0 : ℤ) : w646443 p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (w646443 p) p]
    exact fun h => hx (h.mul_right (x 1))
  have w832455 : ((x 1 : ℤ) : w646443 p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (w646443 p) p]
    exact fun h => hx (h.mul_left (x 0))
  have w468756 : w454857 p (w652651 a b x) =
      C (((x 1 : ℤ) : w646443 p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : w646443 p) ^ b) * X 1 ^ a := by
    simp [w454857, w652651]
  have hpd : pderiv 0 (w454857 p (w652651 a b x)) = C ((b : w646443 p) * ((x 1 : ℤ) : w646443 p) ^ a) * X 0 ^ (b - 1) := by
    rw [w468756, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : w646443 p) * ((x 1 : ℤ) : w646443 p) ^ a ≠ 0 := mul_ne_zero w791419 (pow_ne_zero _ w832455)
  have hX : ¬ (X 0 : w669257 p) ∣ w454857 p (w652651 a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → w646443 p)) he
    rw [w468756] at h
    simp [zero_pow hb.ne', w683052] at h
  have w763024 : IsRelPrime (X 0 : w669257 p) (w454857 p (w652651 a b x)) := by
    intro d w311473 w954294
    obtain ⟨e, he⟩ := w311473
    rcases w315569.irreducible.isUnit_or_isUnit he with hd | hu
    · exact hd
    · exact absurd (dvd_trans ⟨↑hu.unit⁻¹, by rw [he, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩ w954294) hX
  have w300456 : IsRelPrime (C ((b : w646443 p) * ((x 1 : ℤ) : w646443 p) ^ a) : w669257 p) (w454857 p (w652651 a b x)) :=
    fun d hd _ => isUnit_of_dvd_unit hd ((Ne.isUnit hc).map C)
  refine ⟨(C ((b : w646443 p) * ((x 1 : ℤ) : w646443 p) ^ a) * X 0 ^ (b - 1)) ^ p,
    C (b : w646443 p) * X 1 ^ p * w116538 p (w652651 a b x),
    -(C (b : w646443 p) * X 1 ^ p * pderiv 0 (w454857 p (w652651 a b x))), p • ((b - 1) • w439130.v447140.wt a b 0), ?_,
    (w367424 _ ((isWeightedHomogeneous_X (w646443 p) (w439130.v447140.wt a b) 0).pow (b - 1))).pow p,
    (w300456.mul_left w763024.pow_left).pow_left, ?_⟩
  · rw [w603970, hpd]
  · rw [(w112323 p a b 0 (w652651 a b x)).1, ← map_neg]
    congr 1
    ring

end w439130.v447140.w851393
