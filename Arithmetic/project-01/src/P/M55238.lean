import Mathlib
set_option autoImplicit false

namespace w675311.E.w853896
open MvPolynomial
variable {A L σ J : Type} [CommRing A] [Field L]

theorem int (O : ValuationSubring L) {x : L} (h : IsIntegral ℤ x) : x ∈ O := by
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O)).1 h.tower_top
  exact y.2

theorem lift (ι : A →+* L) {D : L} {q : MvPolynomial σ L} (h : ∀ α, ∃ x, ι x = D * q.coeff α) : ∃ q₀, map ι q₀ = C D * q := by
  choose x hx using h
  refine ⟨∑ α ∈ q.support, monomial α (x α), ?_⟩
  conv_rhs => rw [q.as_sum, Finset.mul_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, hx, C_mul_monomial]

theorem w319400 [Fintype J] {ι : A →+* L} (inj : Function.Injective ι) (D : A) {H q : J → MvPolynomial σ L} {H₁ : J → MvPolynomial σ A} {f : MvPolynomial σ A}
    (hq : ∀ j α, ∃ x, ι x = ι D * (q j).coeff α) (hH : ∀ j, map ι (H₁ j) = C (ι D) * H j) (e : map ι f = ∑ j, q j * H j) : C (D ^ 2) * f ∈ Ideal.span (Set.range H₁) := by
  choose q₀ h using fun j => lift ι (hq j)
  refine Ideal.mem_span_range_iff_exists_fun.2 ⟨q₀, map_injective ι inj ?_⟩
  rw [map_sum, map_mul, e, map_C, map_pow, map_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, h, hH]; ring

theorem v454453 (O : ValuationSubring L) {D t : L} {e : ℕ} {a : Fin (e + 1) → L} (hD : D ∈ O) (ha : ∀ k, D * a k ∈ O) (h : t ^ (e + 1) = ∑ k, a k * t ^ (k : ℕ)) : D * t ∈ O := by
  refine (O.valuation_le_one_iff _).1 (not_lt.1 fun l => ?_)
  have t1 : 1 < O.valuation t := l.trans_le ((map_mul _ _ _).trans_le (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hD)))
  have p : 0 < O.valuation t ^ e := pow_pos (one_pos.trans t1) e
  have k := O.valuation.map_sum_le (s := Finset.univ) (f := fun k => D * (a k * t ^ (k : ℕ))) (g := O.valuation t ^ e) fun k _ => by
    rw [← mul_assoc, map_mul, map_pow]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (ha k))).trans (pow_le_pow_right₀ t1.le k.is_le)
  rw [← Finset.mul_sum, ← h, pow_succ', ← mul_assoc, map_mul, map_pow] at k
  exact k.not_gt (lt_mul_of_one_lt_left p l)

theorem row {N : ℕ} (O : ValuationSubring L) {D : L} (w109557 : D ≠ 0) {P P' : Matrix (Fin N) (Fin N) L} (pp : P * P' = 1) (h : ∀ i j, D * P' i j ∈ O) {l : Fin N → L} {j : Fin N}
    (u : O.valuation (l j) = 1) : ∃ i, (fun m => D * P i m) ≠ 0 ∧ O.valuation (D ^ 2) ≤ O.valuation (∑ m, l m * (D * P i m)) := by
  have n : O.valuation (D ^ 2) ≠ 0 := (map_ne_zero _).2 (pow_ne_zero 2 w109557)
  obtain ⟨i, hi⟩ : ∃ i, O.valuation (D ^ 2) ≤ O.valuation (∑ m, l m * (D * P i m)) := by
    by_contra! c
    have k := O.valuation.map_sum_lt n (s := Finset.univ) (f := fun i => D * P' j i * ∑ m, l m * (D * P i m)) fun i _ =>
      ((map_mul _ _ _).trans_le (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h j i)))).trans_lt (c i)
    have e : ∑ i, D * P' j i * ∑ m, l m * (D * P i m) = D ^ 2 * P'.mulVec (P.mulVec l) j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
    rw [e, Matrix.mulVec_mulVec, mul_eq_one_comm.1 pp, Matrix.one_mulVec, map_mul, u, mul_one] at k
    exact lt_irrefl _ k
  refine ⟨i, fun z => n (le_zero_iff.1 (hi.trans_eq ?_)), hi⟩
  rw [Finset.sum_eq_zero fun m _ => by rw [show D * P i m = 0 from congrFun z m, mul_zero], map_zero]
end w675311.E.w853896
