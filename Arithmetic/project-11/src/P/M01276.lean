import P.M93603
import Q.M43683

noncomputable section

namespace w403962.w759676

open MvPolynomial w548559 w357961.w560388.w846893

private theorem w757193 {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (m : ℕ)
    (x y : WittVector p A) :
    (∀ j ≤ m, x.coeff j = y.coeff j) ↔
      WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y := by
  refine ⟨fun h => TruncatedWittVector.ext fun i => ?_, fun h j hj => ?_⟩
  · rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i (Nat.lt_succ_iff.mp i.isLt)
  · simpa only [WittVector.coeff_truncate] using
      congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h

private theorem w587723 (e : ℤ) {n : ℕ} (hn : 0 < n) :
    e.toNat % n = ((e % (n : ℤ)).toNat + (-e).toNat) % n := by
  have h := Int.toNat_of_nonneg (Int.emod_nonneg e (by omega : (n : ℤ) ≠ 0))
  rw [← Int.natCast_inj, Int.natCast_mod, Int.natCast_mod, Nat.cast_add, h, Int.emod_add_emod]
  congr 1
  omega

private theorem w583475 {R : Type} [CommRing R] {X u' v c a w y : R} {N P r : ℕ}
    (h : X * (c * v) ^ N = (c * v) ^ P * u') (w573381 : v ^ P = v ^ (r + N)) (hc : c * a = 1)
    (hw : v * w = 1) :
    y * X = v ^ r * (y * c ^ P * a ^ N * u') := by
  have h1 : (c * a) ^ N = 1 := by rw [hc, one_pow]
  have h2 : (c * a * (v * w)) ^ N = 1 := by rw [hc, hw, one_mul, one_pow]
  linear_combination (a * w) ^ N *
      (y * h + y * c ^ P * u' * w573381 - y * c ^ P * u' * v ^ (r + N) * h1) -
    (y * X - v ^ r * (y * c ^ P * a ^ N * u')) * h2

theorem w182435 : ∀ (p : ℕ) [Fact p.Prime], w561688 p := by
  intro p _ A _ _ m e x u u' x' a _ hu h
  have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have key : u = WittVector.teichmuller p (u.coeff 0) * (WittVector.teichmuller p a * u) := by
    rw [← mul_assoc, ← map_mul, hu, map_one, one_mul]
  have w573381 : (WittVector.teichmuller p a * u).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_comm, hu]
  generalize WittVector.teichmuller p a * u = v at key w573381 ⊢
  generalize u.coeff 0 = c at key hu ⊢
  subst key
  rw [w757193] at h ⊢
  simp only [map_mul, map_pow] at h ⊢
  refine w583475 (w := WittVector.truncate (m + 1) v ^ (p ^ m - 1)) h ?_ ?_ ?_
  · rw [← map_pow, ← map_pow, w867448.w282287 w573381, w867448.w282287 w573381 (_ + _),
      w587723 e (by exact_mod_cast hp), Nat.cast_pow]
  · rw [← map_mul, ← map_mul, hu, map_one, map_one]
  · rw [← pow_succ', Nat.sub_add_cancel hp, ← map_pow, w189424 w573381]

theorem w744530 : w864250 := by
  intro R A ι κ _ _ f d N q y G z i₀ hq hG
  rw [eval₂_eq, Finset.mul_sum]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_prod]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hz : z i₀ ^ N = z i₀ ^ (N - Finsupp.weight d b) * ∏ v ∈ b.support, (z i₀ ^ d v) ^ b v := by
    have hw : ∑ v ∈ b.support, d v * b v = Finsupp.weight d b := by
      simp [Finsupp.weight_apply, Finsupp.sum, mul_comm]
    simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum, hw, ← pow_add, Nat.sub_add_cancel (hq b hb)]
  have hG' : ∏ v ∈ b.support, eval₂ f z (G v) ^ b v =
      (∏ v ∈ b.support, (z i₀ ^ d v) ^ b v) * ∏ v ∈ b.support, y v ^ b v := by
    simp_rw [← Finset.prod_mul_distrib, ← mul_pow, hG]
  rw [hG', hz]
  ring

end w403962.w759676
