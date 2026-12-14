import P.M72217

noncomputable section

namespace w439130.w893729.w122520

open Polynomial
open v287062.w380462 (w045111 w905492 w947746)

local notation "𝐗" => Polynomial.X

theorem w591228 : IsUnit (244109376 : w045111) := by
  simpa using w905492 244109376 (by norm_num)

def A : w045111[X] := 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25

def B : w045111[X] := 25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1

theorem w581526 (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 : R[X]) = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem w316289 (R : Type) [CommRing R] :
    derivative (25 * 𝐗 ^ 8 - 𝐗 ^ 6 - 25 * 𝐗 ^ 2 + 1 : R[X]) = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem w764535 : derivative A = 8 * 𝐗 ^ 7 - 150 * 𝐗 ^ 5 - 2 * 𝐗 := w581526 _

theorem w772053 : derivative B = 200 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 50 * 𝐗 := w316289 _

theorem w796762 : A.natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem w465936 : A.Monic := by
  simp only [A]
  monicity!

theorem w722952 : A.reverse = B := by
  rw [Polynomial.reverse, w796762, A, B]
  simp only [← C_ofNat, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial,
    reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

theorem w589840 : (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗) * A +
    (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813) * derivative A = 244109376 * 𝐗 := by
  rw [w764535, A]
  ring

theorem w983849 : (-976625000 * 𝐗 ^ 6 - 22786250 * 𝐗 ^ 4 - 1041650 * 𝐗 ^ 2 + 244109376) * B +
    (122078125 * 𝐗 ^ 7 + 1627500 * 𝐗 ^ 5 + 65100 * 𝐗 ^ 3 - 122075521 * 𝐗) * derivative B = 244109376 := by
  rw [w772053, B]
  ring

theorem w453561 : IsUnit (244109376 : w045111[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr w591228

theorem w824919 : IsCoprime B (derivative B) := w947746 w453561 w983849

theorem w440640 : A.map w045111.subtype = 𝐗 ^ 8 - 25 * 𝐗 ^ 6 - 𝐗 ^ 2 + 25 := by
  simp [A]

theorem w551156 : (A.map w045111.subtype).Separable := by
  rw [Polynomial.Separable, w440640]
  refine w947746 (u := -62504 * 𝐗 ^ 6 + 130150 * 𝐗 ^ 4 + 6508750 * 𝐗 ^ 2 + 244109376)
    (v := 7813 * 𝐗 ^ 7 - 65100 * 𝐗 ^ 5 - 1627500 * 𝐗 ^ 3 - 40695313 * 𝐗) (w := 6102734400)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [w581526]
  ring

theorem w868551 : A.coeff 8 = 1 := by
  have := w465936
  rw [Monic, leadingCoeff, w796762] at this
  exact this

theorem w995974 : B.coeff 0 = 1 := by
  rw [← w722952, coeff_zero_reverse]
  exact w465936

theorem w386520 : A.coeff 0 = 25 := by
  simp [A, coeff_X_pow]

theorem w763953 : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem w598701 : (𝐗 : w045111[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := w453561.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-41672 * 𝐗 ^ 5 + 260350 * 𝐗 ^ 3 + 9763750 * 𝐗),
    w * (5209 * 𝐗 ^ 6 - 65100 * 𝐗 ^ 4 - 1627500 * 𝐗 ^ 2 - 7813), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, w589840, ← mul_assoc, hw, one_mul]

theorem w595605 : Algebra.FormallyUnramified w045111 (w045111[X] ⧸ Ideal.span {A, derivative A}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId w045111 _) ?_
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (p.coeff 0) - p).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ w598701

theorem v852754 (k : Type) [Field k] [Algebra w045111 k] (c : k) (ha : aeval c A = 0)
    (hd : aeval c (derivative A) = 0) : c = 0 := by
  have h := congrArg (aeval c) w589840
  simp only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] at h
  have hu : IsUnit (aeval c (244109376 : w045111[X])) := w453561.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end w439130.w893729.w122520
