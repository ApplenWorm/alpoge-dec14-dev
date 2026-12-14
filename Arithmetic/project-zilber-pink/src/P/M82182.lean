import P.M40802

set_option autoImplicit false
namespace w399838.w447439
variable {R j k : ℕ} {f : ℝ → ℝ} {P : ℕ → Prop}
theorem w384715 (h : ∃ c ≤ A j R, P c) (e : j ≤ k := by decide) : ∃ c ≤ A k R, P c := h.imp fun _ p => ⟨w693945.up p.1 e, p.2⟩
theorem v687841 (h : ∃ c ≤ A j (A k R), P c) : ∃ c ≤ A (j + k) R, P c := w693945.w400815 ▸ h
variable (B : w524132 R)
include B
theorem w042049 : w497977 (A j R) fun _ => 3 := w153357 B (a := 3) (w693945.w220534 B (by decide))
theorem v780494 {a : ℝ} (h : |a| ≤ R) : w497977 (A j R) fun _ => |a| := fun x p =>
  ((abs_abs a).trans_le h).trans ((le_abs_self _).trans (w153357 B (w693945.v381367 le_rfl) x p))
theorem w391192 (h : w497977 (A j R) f) : ∃ a ≤ A (j + 1) R, ∀ x, 2 ≤ x → f x ≤ x ^ a := ⟨2 * A j R, w693945.v665522 B (w693945.w220534 B (by decide)) le_rfl,
  fun x p => (le_abs_self _).trans ((h x (by linarith)).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) _))⟩
end w399838.w447439
