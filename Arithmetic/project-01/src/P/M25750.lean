import Mathlib

open Module
namespace w357067.w094256

theorem w539765 {R : Type} [Ring R] (T : R) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), T ^ i = (1 + T) * ∑ i ∈ Finset.range k, (T ^ 2) ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      mul_add, ← pow_mul, add_mul 1 T (T ^ _), one_mul, pow_succ' T (2 * k), add_assoc]

theorem w408886 {R : Type} [Ring R] (S : R) (k : ℕ) :
    ∃ U V : R, ∑ i ∈ Finset.range k, (1 + 4 * S) ^ i = k + 2 * U ∧ (1 + 4 * S) ^ k = 1 + 2 * V := by
  induction k with
  | zero => exact ⟨0, 0, by simp⟩
  | succ k ih =>
    obtain ⟨U, V, a, b⟩ := ih
    refine ⟨U + V, V + 2 * S + 4 * (V * S), ?_, ?_⟩
    · rw [Finset.sum_range_succ, a, b]
      push_cast
      noncomm_ring
    · rw [pow_succ, b]
      noncomm_ring

theorem w555657 {R : Type} [Ring R] {k : ℕ} (w450000 : k ≠ 0) : ∃ v : ℕ, ∀ S : R, ∃ U : R,
    ∑ i ∈ Finset.range k, (1 + 4 * S) ^ i = 2 ^ v • (1 + 2 * U) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
    · obtain ⟨v, h⟩ := ih m (by omega) (by omega)
      refine ⟨v + 1, fun S => ?_⟩
      obtain ⟨U, e⟩ := h (2 * S + 4 * (S * S))
      refine ⟨S + U + 2 * (S * U), ?_⟩
      rw [w539765, show (1 + 4 * S) ^ 2 = 1 + 4 * (2 * S + 4 * (S * S)) by noncomm_ring, e,
        mul_smul_comm, pow_succ, mul_smul]
      congr 1
      noncomm_ring
    · refine ⟨0, fun S => ?_⟩
      obtain ⟨U, -, a, -⟩ := w408886 S (2 * m + 1)
      refine ⟨m + U, ?_⟩
      rw [a, pow_zero, one_smul]
      push_cast
      noncomm_ring

theorem v144756 {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] (B : ℕ → Λ) {k : ℕ} (w450000 : k ≠ 0)
    (h : B k = B 0) (T : ∀ j : ℕ, ∃ S : Λ →+ Λ, ∀ i < k, ∃ z, B (i + 1) = B i + 4 • S (B i) + 2 ^ j • z) :
    B 1 = B 0 := by
  obtain ⟨v, w573381⟩ := w555657 (R := Module.End ℤ Λ) w450000
  have c {a b : Λ} {m : ℕ} (e : 2 ^ m • a = 2 ^ m • b) : a = b :=
    smul_right_injective Λ (pow_ne_zero m (two_ne_zero' ℤ)) (by
      simpa only [← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat] using e)
  have w269440 (U : Module.End ℤ Λ) (m : ℕ) : ∀ D z : Λ, D + 2 • U D = 2 ^ m • z → ∃ w, D = 2 ^ m • w := by
    induction m with
    | zero => exact fun D _ _ => ⟨D, by simp⟩
    | succ m ih =>
      intro D z e
      obtain ⟨D', rfl⟩ : ∃ D', D = 2 • D' :=
        ⟨2 ^ m • z - U D, by rw [smul_sub, ← mul_smul, ← pow_succ', ← e, add_sub_cancel_right]⟩
      obtain ⟨w, rfl⟩ := ih D' z (c (m := 1) (by
        rw [pow_one, smul_add, ← mul_smul 2 (2 ^ m), ← pow_succ', ← e, map_nsmul]))
      exact ⟨w, by rw [← mul_smul, ← pow_succ']⟩
  have key (m : ℕ) : ∃ w, B 1 - B 0 = 2 ^ m • w := by
    obtain ⟨S, hS⟩ := T (v + m)
    obtain ⟨U, hU⟩ := w573381 S.toIntLinearMap
    set A : Module.End ℤ Λ := 1 + 4 * S.toIntLinearMap with hA
    have a (x) : A x = x + 4 • S x := by simp [hA]
    have d (i) (l : i < k) : ∃ z, B (i + 1) - B i = (A ^ i) (B 1 - B 0) + 2 ^ (v + m) • z := by
      induction i with
      | zero => exact ⟨0, by simp⟩
      | succ i ih =>
        obtain ⟨z, e⟩ := ih (by omega)
        obtain ⟨x, ex⟩ := hS i (by omega)
        obtain ⟨y, w445233⟩ := hS (i + 1) l
        rw [← a] at ex w445233
        refine ⟨A z + y - x, ?_⟩
        rw [pow_succ', Module.End.mul_apply, smul_sub, smul_add, ← map_nsmul, add_sub, ← add_assoc,
          ← map_add, ← e, map_sub, w445233]
        nth_rw 2 [ex]
        abel
    choose! z hz using d
    have s := Finset.sum_range_sub B k
    rw [Finset.sum_congr rfl fun i l => hz i (Finset.mem_range.1 l), Finset.sum_add_distrib,
      ← LinearMap.sum_apply, hU, ← Finset.smul_sum, h, sub_self, pow_add, mul_smul] at s
    refine w269440 U m _ (-∑ i ∈ Finset.range k, z i) (c (m := v) ?_)
    rw [smul_neg, smul_neg, eq_neg_iff_add_eq_zero, ← s, LinearMap.smul_apply]
    simp
  let b := Free.chooseBasis ℤ Λ
  refine sub_eq_zero.1 (b.ext_elem fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  obtain ⟨w, e⟩ := key (b.repr (B 1 - B 0) i).natAbs
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := 2 ^ (b.repr (B 1 - B 0) i).natAbs)
    ⟨b.repr w i, ?_⟩ ?_
  · conv_lhs => rw [e]
    simp
  · rw [Int.natAbs_pow]
    exact Nat.lt_two_pow_self

end w357067.w094256
