import P.M42450
import P.M44305
import P.M06210
import P.M18742

set_option autoImplicit false
namespace w837530.J
open w581521 w175273
open w399838 (w265480 w886645 w733626)
open w399838.J (v858877 B)
abbrev w196953 := w399838.J.w196953
variable {m i : ℕ} {S : w911996} {X Y : (ℕ → ℕ) → Prop}
theorem up (h : w196953 m i X) (m' i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : w196953 m' i' X := fun _ g l => w399838.J.w196953.at h g l i' a b
theorem w464246 (h : w196953 m i X) (h' : w196953 m i Y) : w196953 m i fun F => X F ∧ Y F := fun F g l => ⟨h F g l, h' F g l⟩
theorem v512875 (j : ∀ F, w265480 F → X F → Y (w733626 F)) (h : w196953 m i X) : w196953 m (1 + i) Y := w399838.J.w196953.v873229 fun F g l => j _ (w399838.J.w806650 g i) (h F g l)
theorem w426023 {X Y : (ℕ → ℕ) → w911996 → Prop} (j : w948981 X Y) (p : w196953 m i (w028937 · S)) (h : w196953 m i (X · S)) : w196953 m (1 + i) (Y · S) :=
  w399838.J.w196953.v873229 fun F g l => j _ S (p F g l) (h F g l)
theorem lo (M : v858877 Y) (k n : ℕ) (j : ∀ F, w265480 F → X F → Y (w733626^[k] (w399838.v023688 (w733626^[n] F)))) (h : w196953 m i X) (a : 6 ≤ m := by decide)
    (b : n + i ≤ 999 := by decide) : w196953 (m + 1) k Y :=
  w399838.J.w196953.v023688 M k (i := n + i) (fun g => by rw [Function.iterate_add_apply]; exact j _ (w399838.J.w806650 g i) (h _ g le_rfl)) a b
theorem w084999 : v858877 (w493620 · S) := fun F G l h D R s y k _ ξ t p w => by
  have := h D R s y k ξ t p w
  have z : 0 ≤ w228282.w642562.ht ξ := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left (by simpa using w ∅ (by simp)) (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := k)))
  have w575353 : 0 ≤ w228282.w642562.w909225 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l R)) (by positivity))
theorem w042864 : v858877 (w882008 · S) := fun F G l h D R s A a y y' k₀ k _ _ b c d => (h D R s A a y y' k₀ k b c d).imp
  (fun ⟨U, N, u1, w780697, w991243, u4, w801816⟩ => ⟨U, N, u1, w780697, w991243, u4.trans (pow_le_pow_right₀ (by linarith) (l R)), w801816⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀
      (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]) (l R)) _) (Nat.cast_nonneg _))
theorem w233383 : v858877 (w269973 · S) := fun F G l h D R s A a y y' k _ ξ b c => (h D R s A a y y' k ξ b c).imp
  (fun ⟨U, N, u1, w780697, w991243, u4, w801816⟩ => ⟨U, N, u1, w780697, w991243, u4, w801816.trans (pow_le_pow_right₀ (by linarith) (l R))⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀ (by linarith) (l R)) _) (Nat.cast_nonneg _))
theorem w338266 (h0 : w228282.w642562.v019152) : v858877 (w133879 · S) := fun F G l h g M lv a f R w785716 μ b 𝒢 c x d H e =>
  let ⟨ω, u, v⟩ := h g M lv a f R w785716 μ b 𝒢 c x d H e
  ⟨ω, u.trans (pow_le_pow_right₀ (by linarith [(w056784.P.w273801 h0 e).2.2, Nat.cast_nonneg (α := ℝ) d]) (l R)), v⟩
theorem w991331 : v858877 (w211209 · S) := fun F G l h g r M R b lv w785716 s δ V c =>
  let ⟨u, v, w⟩ := h g r M R b lv w785716 s δ V c
  ⟨u, v.trans (l _), fun W o i => let ⟨P, p1, ⟨⟨k, w456038, w475049⟩, p2⟩, w042049⟩ := w W o i; ⟨P, p1, ⟨⟨k, w456038.trans (l _), w475049⟩, p2⟩, w042049⟩⟩
end w837530.J
