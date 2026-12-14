import P.M93984
import P.M85223
import P.M87784
import P.M07877
set_option autoImplicit false

namespace w675311.B
open MvPolynomial
theorem w997633 : w632873 := by
  refine ⟨fun K _ _ p τ z h => ?_, fun F _ _ w b h => (mul_le_mul_of_nonneg_right (E291425.w179779 w h) (Nat.cast_nonneg _)).trans_eq (inv_mul_cancel₀ (zero_lt_one.trans (E291425.w763459 w)).ne')⟩
  obtain ⟨a, b, n, rfl⟩ := w749787.w972899 h
  obtain ⟨c, hc⟩ := w675311.w593353.w000881 (map (algebraMap ℤ ℚ) a)
  obtain ⟨c', hc'⟩ := w675311.w593353.w000881 (map (algebraMap ℤ ℚ) b)
  have z : ∀ f : MvPolynomial (Fin p) ℤ, pderiv none (rename some f) = 0 := fun f => pderiv_eq_zero_of_notMem_vars fun m => by simpa using mem_vars_rename _ _ m
  have d : pderiv none (rename some b * X none - rename some a) = rename some b := by simp [z]
  refine ⟨rename some b * X none - rename some a, c + c', ?_, by rwa [d, aeval_rename], fun F _ _ y e m => ?_⟩
  · rw [map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
    exact sub_eq_zero.2 (mul_div_cancel₀ _ n)
  · rw [d, aeval_rename] at m
    rw [map_sub, map_mul, aeval_rename, aeval_rename, aeval_X, sub_eq_zero, mul_comm, ← eq_div_iff m] at e
    have h1 := hc F (y ∘ some)
    have h2 := hc' F (y ∘ some)
    rw [aeval_map_algebraMap] at h1 h2
    rw [e, Nat.cast_add, add_mul]
    exact (w675311.w593353.w157548 _ _).trans (add_le_add h1 h2)
theorem w807992 : w639336 → w632873 := fun _ => w997633

end w675311.B
