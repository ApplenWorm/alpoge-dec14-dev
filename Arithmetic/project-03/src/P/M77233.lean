module
public import P.M53251

@[expose] public section

namespace w439130.v447140.w851393
open MvPolynomial

theorem w103192 : w783950 := by
  intro p _ a b h om Q hom
  obtain ⟨u, v, g, w, rfl, hu, hrel, -⟩ := hom
  classical
  have w462571 : ∀ n : ℕ, (u ^ n).IsWeightedHomogeneous (w439130.v447140.wt a b) (w * n) := by
    intro n
    induction n with
    | zero => simpa using isWeightedHomogeneous_one (σ := Fin 2) (R := w646443 p) (w439130.v447140.wt a b)
    | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hu
  set N := Q.natDegree
  set Q' : w101355 p := ∑ i ∈ Finset.range (N + 1),
    Polynomial.C (Q.coeff i * u ^ (N - i)) * (Polynomial.X - Polynomial.C v) ^ i with hQ'
  have key : Polynomial.eval₂RingHom Polynomial.C (Polynomial.C u * Polynomial.X + Polynomial.C v) Q' =
      Polynomial.C (u ^ N) * Q := by
    rw [hQ']
    simp only [map_sum, map_mul, map_pow, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    conv_rhs => rw [Q.as_sum_range_C_mul_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [add_sub_cancel_right]
    simp only [map_mul, map_pow, mul_pow]
    rw [← pow_sub_mul_pow (Polynomial.C u) hi']
    ring
  refine ⟨u ^ N, w * N, Q'.natDegree, fun j => Q'.coeff j, w462571 N, hrel.pow_left, fun j => by simp, ?_⟩
  rw [← key, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]

end w439130.v447140.w851393
