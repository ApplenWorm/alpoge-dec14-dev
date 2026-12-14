import P.M55354
import P.M74091
set_option autoImplicit false

noncomputable section
namespace w258468.w502981
open MvPolynomial Set

theorem w142688 : w258468.w478702 := by
  intro K _ _ n b z P h ⟨M, l, A, Q, F, dA, w926911, _, ⟨y, q, i₀, q0, w828684⟩, w137746, w772004, tg⟩
  have a0 : ∀ i, aeval z (A i) ≠ 0 := fun i e => mul_ne_zero i₀.2.1 (q0 i) ((i₀.2.2 i).trans (w807418 h e i₀.1))
  refine ⟨M, l, A, dA, ?_⟩
  intro x
  have e : ∀ i, aeval x (Q (some i)) = z i * aeval x (Q none) := fun i => by
    have := up h (a0 0) A (rename Sum.inr (Q (some i)) - X (Sum.inl i) * rename Sum.inr (Q none)) fun y q m => by
      rw [map_sub, map_mul, eval_rename, eval_rename, eval_X]
      exact sub_eq_zero.2 (w137746 y q m i)
    rw [map_sub, map_mul, aeval_rename, aeval_rename, aeval_X] at this
    exact sub_eq_zero.1 this
  have n0 : aeval x (Q none) ≠ 0 := fun t => w828684 (by
    have := v105279 h (a0 0) A (rename Sum.inr (Q none)) (by rw [aeval_rename]; exact t) i₀
    rwa [eval_rename] at this)
  have m : ∀ o, aeval x (Q o) ∈ IntermediateField.adjoin ℂ (range x) := fun o =>
    IntermediateField.algebra_adjoin_le_adjoin ℂ _ ((Algebra.adjoin_range_eq_range_aeval ℂ x).ge ⟨Q o, rfl⟩)
  refine ⟨fun c => ⟨div_ne_zero (a0 c) (a0 0), fun r s => ?_⟩, fun i => ?_, aeval x (Q none), n0, fun O o => ?_⟩
  · have f : ∀ j, F c j ∈ w955610.w001567 ℂ fun i => x i / x c := fun j => by
      have := up h (a0 c) A (rename Sum.inr (F c j)) fun y q m => by
        rw [eval_rename]
        exact w772004 y c q m j
      rw [aeval_rename] at this
      rw [show (fun i => x i / x c) = fun i => aeval z (A i) / aeval z (A c) from funext fun i => div_div_div_cancel_right₀ (a0 0) _ _]
      exact this
    obtain ⟨J, t⟩ := tg c r fun j => s (f j)
    exact ⟨J, fun w u => t w fun j => u _ (f j)⟩
  · rw [eq_div_of_mul_eq n0 (e i).symm]
    exact div_mem (m _) (m _)
  · have v : ∀ j, O.valuation (aeval x (Q j)) ≤ w803620.ht x O ^ b := fun j =>
      v759039 O o (le_max_left _ _) (fun i => (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)).trans (le_max_right _ _)) (w926911 j)
    obtain ⟨i, -, t⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (z i)
    rcases max_choice 1 (w955610.w874281 O z) with u | u
    · rw [show w803620.ht z O = 1 from u, mul_one]
      exact v none
    · rw [show w803620.ht z O = O.valuation (z i) from u.trans t, ← map_mul, mul_comm, ← e i]
      exact v _
end w258468.w502981
