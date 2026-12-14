module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace w883580

theorem w313639 (f : ℤ → ℝ) (c : ℤ) (L : ℕ) :
    ∑ j ∈ Finset.range L, f (c + j) = ∑ x ∈ Finset.Ico c (c + L), f x := by
  apply Finset.sum_nbij' (fun j : ℕ => c + j) (fun x => (x - c).toNat)
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢
    omega
  · intro x hx
    simp only [Finset.mem_range, Finset.mem_Ico] at hx ⊢
    omega
  · intro j _
    simp
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    omega
  · intro j _
    rfl

theorem w086091 (f : ℤ → ℝ) (c : ℤ) (b T : ℕ) :
    ∑ t ∈ Finset.range T, ∑ i ∈ Finset.range b, f (c + t * b + i) =
      ∑ j ∈ Finset.range (T * b), f (c + j) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    push_cast
    ring

theorem w390710 (f : ℤ → ℝ) {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b')
    (h : ∀ x, x < a ∨ b ≤ x → f x = 0) :
    ∑ x ∈ Finset.Ico a b, f x = ∑ x ∈ Finset.Ico a' b', f x := by
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    omega
  · intro x _ hx'
    simp only [Finset.mem_Ico, not_and, not_lt] at hx'
    apply h
    omega

theorem w460794 (R : ℤ) : Finset.Ioc (-R) R = Finset.Ico (-R + 1) (R + 1) := by
  ext x
  simp only [Finset.mem_Ioc, Finset.mem_Ico]
  omega

end w883580
