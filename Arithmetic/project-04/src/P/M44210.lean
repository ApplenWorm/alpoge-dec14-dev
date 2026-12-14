module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open Finset

theorem AddSubgroup.w313233 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : AddSubgroup (ι → ℤ)) [H.FiniteIndex] [DecidablePred (· ∈ H)] (U : ι → ℕ) :
    ∏ i, (U i + 1) ≤
      H.index * #{x ∈ Fintype.piFinset (fun i => Icc (-(U i : ℤ)) (U i)) | x ∈ H} := by
  classical
  have hfin : Finite ((ι → ℤ) ⧸ H) :=
    AddSubgroup.index_ne_zero_iff_finite.mp AddSubgroup.FiniteIndex.index_ne_zero
  let _ : Fintype ((ι → ℤ) ⧸ H) := Fintype.ofFinite _
  set q : (ι → ℤ) → (ι → ℤ) ⧸ H := QuotientAddGroup.mk
  set S := #{x ∈ Fintype.piFinset (fun i => Icc (-(U i : ℤ)) (U i)) | x ∈ H}
  set B : Finset (ι → ℤ) := Fintype.piFinset (fun i => Icc (0 : ℤ) (U i)) with hB
  have hcard : #B = ∏ i, (U i + 1) := by
    simp only [hB, Fintype.card_piFinset, Int.card_Icc, sub_zero]
    exact Finset.prod_congr rfl fun i _ => by omega
  have w270743 : ∀ y, #{x ∈ B | q x = y} ≤ S := by
    intro y
    rcases Finset.eq_empty_or_nonempty {x ∈ B | q x = y} with he | ⟨s, hs⟩
    · simp [he]
    rw [Finset.mem_filter] at hs
    refine Finset.card_le_card_of_injOn (fun x : ι → ℤ => x - s) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => ?_, ?_⟩
      · have h1 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx.1 i)
        have h2 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hs.1 i)
        rw [Finset.mem_Icc]
        change -(U i : ℤ) ≤ x i - s i ∧ x i - s i ≤ U i
        constructor <;> omega
      · have h := (QuotientAddGroup.eq (s := H) (a := s) (b := x)).mp (hs.2.trans hx.2.symm)
        rwa [neg_add_eq_sub] at h
    · intro a _ b _ hab
      exact sub_left_injective hab
  calc ∏ i, (U i + 1) = #B := hcard.symm
    _ = ∑ y, #{x ∈ B | q x = y} :=
        Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_univ _
    _ ≤ ∑ _y : (ι → ℤ) ⧸ H, S := Finset.sum_le_sum fun y _ => w270743 y
    _ = H.index * S := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, AddSubgroup.index,
          Nat.card_eq_fintype_card]
