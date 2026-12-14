module

public import Mathlib
public import P.M05803

@[expose] public section

namespace w439130.w611278.v276569

open Polynomial

private theorem w297703 {k : Type} [Field k] [Infinite k]
    {T : Finset ℤ} {a : ℤ → k} (ha : ∀ c : k, c ≠ 0 → ∑ j ∈ T, c ^ j * a j = 0) :
    ∀ i ∈ T, a i = 0 := by
  intro i hi
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ j ∈ T, 0 ≤ j + N :=
    ⟨∑ j ∈ T, |j|, fun j hj => by
      have := Finset.single_le_sum (f := fun j : ℤ => |j|) (fun j _ => abs_nonneg j) hj
      linarith [neg_abs_le j]⟩
  have hP : ∑ j ∈ T, C (a j) * X ^ (j + N).toNat = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : k)).infinite_compl.mono ?_)
    intro c hc
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hc
    simp only [Set.mem_ofPred_eq, IsRoot, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    calc ∑ j ∈ T, a j * c ^ (j + N).toNat = c ^ N * ∑ j ∈ T, c ^ j * a j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [← zpow_natCast, Int.toNat_of_nonneg (hN j hj), zpow_add₀ hc]
          ring
      _ = 0 := by rw [ha c hc, mul_zero]
  have h := congrArg (coeff · (i + N).toNat) hP
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h
  rwa [Finset.sum_eq_single_of_mem i hi fun j hj hji => ite_eq_right ?_, ite_eq_left rfl] at h
  have := hN i hi
  have := hN j hj
  omega

theorem w439102 : w433960 := by
  intro k V _ _ _ _ U T x hx i hi
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  refine w297703 (a := fun j => φ (Submodule.Quotient.mk (x j)))
    (fun c hc => ?_) i hi
  have h := congrArg φ ((Submodule.Quotient.mk_eq_zero U).mpr (hx c hc))
  simpa [← Submodule.mkQ_apply, map_sum, map_smul] using h

end w439130.w611278.v276569
