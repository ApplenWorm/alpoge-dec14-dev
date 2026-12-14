import Mathlib
import P.M33870
import P.M96595
import P.M30323

namespace v648205

namespace w507089

open NumberField NumberField.InfinitePlace

noncomputable section

theorem w407007 {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (B : ℕ) :
    ∃ Q : ℕ, Q.Prime ∧ B < Q ∧ ¬ Q ∣ N ∧ ∃ j : ℕ, Odd j ∧ orderOf (N : ZMod Q) = n * j := by
  obtain ⟨j, w578119, hj⟩ := Nat.exists_infinite_primes (max (B + 1) (n + 8))
  have w496850 : B < j := by have := le_max_left (B + 1) (n + 8); omega
  have w034351 : n + 8 ≤ j := le_trans (le_max_right _ _) w578119
  have hjn : n < j := by omega
  obtain ⟨Q, hQ, hdvd, hnd⟩ := w977077 hN hn hj (by omega) hjn
  have : Fact Q.Prime := ⟨hQ⟩
  have w713276 : ((n * j : ℕ) : ZMod Q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd
  have : NeZero ((n * j : ℕ) : ZMod Q) := ⟨w713276⟩
  have h0 : (((Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) : ℤ) : ZMod Q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd
  have w432456 : (Polynomial.cyclotomic (n * j) (ZMod Q)).IsRoot (N : ZMod Q) := by
    rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot, Polynomial.eval_map]
    rw [show ((N : ℕ) : ZMod Q) = (Int.castRingHom (ZMod Q)) ((N : ℕ) : ℤ) by simp]
    rw [Polynomial.eval₂_hom]
    simpa using h0
  have hprim : IsPrimitiveRoot (N : ZMod Q) (n * j) := Polynomial.isRoot_cyclotomic_iff.mp w432456
  have w185483 : n * j ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.mul_pos hn hj.pos)
  have w595136 : (N : ZMod Q) ≠ 0 := hprim.ne_zero w185483
  have w472461 : orderOf (N : ZMod Q) = n * j := hprim.eq_orderOf.symm
  have w032953 : n * j ∣ Q - 1 := w472461 ▸ ZMod.orderOf_dvd_card_sub_one w595136
  have w376242 : 2 ≤ Q := hQ.two_le
  have hle : n * j ≤ Q - 1 := Nat.le_of_dvd (by omega) w032953
  have w061180 : j ≤ n * j := Nat.le_mul_of_pos_left j hn
  refine ⟨Q, hQ, by omega, ?_, j, hj.odd_of_ne_two (by omega), w472461⟩
  intro w314142
  exact w595136 ((ZMod.natCast_eq_zero_iff N Q).mpr w314142)

end

end w507089

end v648205
