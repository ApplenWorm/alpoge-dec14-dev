import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Truncated

noncomputable section
namespace w403962

section w665400
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem w892657 (x : WittVector p R) {i j : ℕ} (h : j < i) :
    ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0 := by
  induction i generalizing j with
  | zero => exact absurd h j.not_lt_zero
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    cases j with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ j => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem w520746 [CharP R p] (x : WittVector p R) (m : ℕ) :
    ∃ y : WittVector p R,
      WittVector.verschiebung x ^ m = (⇑(WittVector.verschiebung (p := p) (R := R)))^[m] y := by
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨WittVector.frobenius y * (⇑(WittVector.frobenius (p := p) (R := R)))^[m] x, ?_⟩
    rw [pow_succ, hy]
    simpa using WittVector.iterate_verschiebung_mul y x m 1

theorem w172910 [CharP R p] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x ^ n) = 0 := by
  obtain ⟨y, hy⟩ := w520746 x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, w892657 y i.2]
  simp

theorem w053878 [CharP R p] (n : ℕ) {a b : ℤ}
    (h : a ≡ b [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (a : WittVector p R) = WittVector.truncate n (b : WittVector p R) := by
  obtain ⟨d, hd⟩ := h.dvd
  have hp : WittVector.truncate n ((p : WittVector p R) ^ n) = 0 :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_p_pow_eq_zero p R i.2.ne]
      simp
  rw [← sub_add_cancel b a, hd]
  push_cast
  rw [map_add, map_mul, hp, zero_mul, zero_add]

end w665400

theorem w574501 {A : Type*} [CommRing A] {m : A} {n : ℕ} (hm : m ^ n = 0)
    (k : ℕ) :
    (1 + m) ^ k *
      ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A) * m ^ i = 1 := by
  obtain _ | n := n
  · have : Subsingleton A := subsingleton_of_zero_eq_one (by simpa using hm.symm)
    exact Subsingleton.elim _ _
  set a : ℕ → ℕ → A := fun k i => (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A)
  have hsplit (k : ℕ) : ∑ i ∈ Finset.range (n + 1), a k i * m ^ i =
      ∑ i ∈ Finset.range n, a k (i + 1) * m ^ (i + 1) + 1 := by
    simp [Finset.sum_range_succ', a]
  have w695039 (k i : ℕ) : a k (i + 1) = a (k + 1) (i + 1) + a (k + 1) i := by
    simp only [a]
    rw [show k + 1 + (i + 1) - 1 = k + i + 1 by omega, show k + 1 + i - 1 = k + i by omega,
      show k + (i + 1) - 1 = k + i by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have w424931 (k : ℕ) : (1 + m) * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
      ∑ i ∈ Finset.range (n + 1), a k i * m ^ i := by
    have hshift : m * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
        ∑ i ∈ Finset.range n, a (k + 1) i * m ^ (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ, mul_left_comm, ← pow_succ', hm, mul_zero,
        add_zero]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [add_mul, one_mul, hshift, hsplit, hsplit, add_right_comm, ← Finset.sum_add_distrib]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun i _ => by rw [w695039 k i, add_mul])
  induction k with
  | zero => rw [pow_zero, one_mul, hsplit]; simp [a]
  | succ k ih => rw [pow_succ, mul_assoc, w424931, ih]

end w403962
