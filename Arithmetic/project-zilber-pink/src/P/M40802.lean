import P.M02019

set_option autoImplicit false
namespace w399838.w447439
def w236842 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def w497977 (c : ℕ) (f : ℝ → ℝ) : Prop := ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
variable {R j a c c' : ℕ} {f g : ℝ → ℝ}
theorem w497977.mono (h : w497977 c f) (l : c ≤ c') : w497977 c' f := fun x p => (h x p).trans (pow_le_pow_right₀ (by linarith) l)
variable (B : w524132 R)
include B
theorem w835813 : w497977 (A j R) fun x => x := w497977.mono (c := 1) (fun x p => by rw [abs_of_nonneg p]; linarith) (w693945.w220534 B (by decide))
theorem w153357 (h : a ≤ A j R) : w497977 (A j R) fun _ => a := w497977.mono (fun x p => (Nat.abs_cast a).trans_le
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))) h
theorem v527400 : w497977 (A j R) fun _ => 1 := by simpa using w153357 B (a := 1) (w693945.w220534 B (by decide))
theorem v638756 : w497977 (A j R) fun _ => 2 := w153357 B (a := 2) (w693945.w220534 B (by decide))
theorem v180813 (p : w497977 (A j R) f) (q : w497977 (A j R) g) : w497977 (A (j + 1) R) fun x => f x + g x := w497977.mono (c := A j R + 1) (fun x h =>
  (abs_add_le _ _).trans (by rw [pow_succ]; nlinarith [p x h, q x h, mul_nonneg h ((abs_nonneg _).trans (p x h))]))
  (w693945.ad B le_rfl (w693945.w220534 B (by decide)))
theorem pm (p : w497977 (A j R) f) (q : w497977 (A j R) g) : w497977 (A (j + 1) R) fun x => f x * g x := w497977.mono (fun x h => by
  rw [abs_mul, pow_add]; exact mul_le_mul (p x h) (q x h) (abs_nonneg _) ((abs_nonneg _).trans (p x h))) (w693945.ad B le_rfl le_rfl)
theorem w857491 (p : w497977 (A j R) f) (h : a ≤ A j R) : w497977 (A (j + 1) R) fun x => f x ^ a := w497977.mono (fun x q => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (p x q) a) (w693945.v665522 B le_rfl h)
end w399838.w447439
