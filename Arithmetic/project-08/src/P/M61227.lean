module
public import P.M61491

@[expose] public section

namespace w387988.w623502

open NumberField Height Finset

private lemma w794568 {K : Type} [Field K] [NumberField K] (x : K)
    (w : InfinitePlace K) : w x ≤ mulHeight₁ x := by
  classical
  have w220781 : 1 ≤ ∏ v ∈ univ.erase w, max (v x) 1 ^ v.mult :=
    one_le_prod₀ fun v _ ↦ one_le_pow₀ (le_max_right _ _)
  calc w x ≤ max (w x) 1 := le_max_left _ _
    _ ≤ max (w x) 1 ^ w.mult := le_self_pow₀ (le_max_right _ _) w.mult_ne_zero
    _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
      rw [← mul_prod_erase univ _ (mem_univ w)]
      exact le_mul_of_one_le_right (by positivity) w220781
    _ ≤ mulHeight₁ x := by
      rw [NumberField.mulHeight₁_eq]
      exact le_mul_of_one_le_right (prod_nonneg fun v _ ↦ by positivity)
        (one_le_finprod fun _ ↦ le_max_right _ _)

private lemma w334343 {K : Type} [Field K] [NumberField K] (x : K) :
    house x ≤ mulHeight₁ x := by
  obtain ⟨φ, -, hφ⟩ := exists_mem_eq_sup' univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact w794568 x _

theorem w774765 : w601318 := by
  intro K _ _ x
  obtain ⟨D, hD, hle, hint⟩ := exists_nat_le_mulHeight₁ x
  exact ⟨w334343 x, D, Nat.pos_of_ne_zero hD, hint, hle⟩

end w387988.w623502
