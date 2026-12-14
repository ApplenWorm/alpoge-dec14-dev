import Mathlib
set_option autoImplicit false

namespace w258468.w042239
theorem v236714 : Primrec Nat.factorial := (Primrec.nat_rec₁ (f := fun n a : ℕ => (n + 1) * a) 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]
theorem w220534 {C : ℕ → ℕ → ℕ} (w591178 : Computable₂ C) {B : ℕ → ℕ} (w010438 : Computable B) : ∃ f : ℕ → ℕ → ℕ, Computable₂ f ∧ ∀ n m, 0 < f n m ∧ ∃ s, n ≤ s ∧ 2 * (C n m + 1) * (n + 3) ≤ s ∧
    (n + 1) * (2 * (C n m + 1) * (n + 3) * (n + 1)) ^ n ≤ s ∧ ∀ l > 0, l ≤ 2 * C n m ∨ l ≤ B s → l ∣ f n m := by
  have w857491 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have n1 : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.succ.comp Primrec.fst
  have t : Primrec fun p : ℕ × ℕ => 2 * (p.2 + 1) * (p.1 + 3) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd)) (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))
  obtain ⟨S, cS, hS⟩ : ∃ S : ℕ × ℕ → ℕ, Primrec S ∧ ∀ n c, S (n, c) = (n + 1) * (2 * (c + 1) * (n + 3) * (n + 1)) ^ n + 2 * (c + 1) * (n + 3) + n :=
    ⟨_, Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp n1 (w857491.comp (Primrec.nat_mul.comp t n1) Primrec.fst)) t) Primrec.fst, fun _ _ => rfl⟩
  have c : Computable fun p : ℕ × ℕ => (2 * C p.1 p.2 + B (S (p.1, C p.1 p.2))).factorial := v236714.to_comp.comp (Computable₂.comp Primrec.nat_add.to_comp
    (Computable₂.comp Primrec.nat_mul.to_comp (Computable.const 2) w591178) (w010438.comp (cS.to_comp.comp (Computable.fst.pair w591178))))
  refine ⟨fun n m => (2 * C n m + B (S (n, C n m))).factorial, c, fun n m => ⟨Nat.factorial_pos _, S (n, C n m), ?_, ?_, ?_, fun l w702372 h => Nat.dvd_factorial w702372 (by omega)⟩⟩ <;> rw [hS] <;> omega
theorem low {C n l L : ℕ} (h : L ≤ (n + 3) * l) : ∃ μ > 0, (∀ b, L * b ≤ μ * (2 * (C + 1) * (n + 3) * b)) ∧ (l ≤ C * μ → l ≤ 2 * C) := by
  have v := Nat.lt_mul_div_succ l (show 0 < 2 * (C + 1) by positivity)
  have v' := Nat.mul_div_le l (2 * (C + 1))
  generalize l / (2 * (C + 1)) = Q at v v'
  exact ⟨Q + 1, Q.succ_pos, fun b => (Nat.mul_le_mul_right b (h.trans (Nat.mul_le_mul_left _ v.le))).trans_eq (by ring), fun o => by nlinarith⟩
theorem w641148 (t n : ℕ) : (t * ((n + 1) * (t * (n + 1)) ^ n)) ^ n < ((t * (n + 1)) ^ n + 1) ^ (n + 1) := by
  rw [← mul_assoc, mul_pow, ← pow_succ']
  exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) n.succ_ne_zero
end w258468.w042239
