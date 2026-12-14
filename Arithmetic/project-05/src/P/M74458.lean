import P.M67267

noncomputable section
namespace w439130.v861911.w428741

namespace w295462

theorem w825274 {F ι : Type} [Field F] (v : AbsoluteValue F ℝ) (w573381 : IsNonarchimedean v) (s : Finset ι)
    (f : ι → F) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w573381 _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem w539347 {F : Type} [Field F] (v : AbsoluteValue F ℝ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    v ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end w295462

open w295462 in
theorem w380744 : w295462 := by
  intro F _ v m M x w573381 hx hM
  rw [Matrix.det_apply']
  refine w825274 v w573381 _ _ _ (pow_nonneg (zero_le_one.trans hx) m) fun σ _ => ?_
  rw [map_mul, w539347, one_mul, map_prod]
  calc ∏ i, v (M (σ i) i) ≤ ∏ _i : Fin m, x := by
        gcongr with i
        exact hM _ _
    _ = x ^ m := by simp

end w439130.v861911.w428741
