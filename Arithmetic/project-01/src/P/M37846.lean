import P.M31542
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w546555
open Filter

theorem w126701 {m : ℕ → ℕ} {δ D M T : ℕ} (h2 : 2 ≤ δ) (p : ∀ j, 0 < m j) (h : ∀ j ≤ T, m j ≤ D) (r j : ℕ)
    (a : D < δ ^ r * m j) (b : j + r * M ≤ T) : ∃ j', j ≤ j' ∧ j' + M ≤ T ∧ ∀ i ≤ M, m (j' + i) ≤ δ * m j' := by
  induction r generalizing j with
  | zero => rw [pow_zero, one_mul] at a; exact absurd (h j (by omega)) (by omega)
  | succ r ih =>
    rw [Nat.succ_mul] at b
    by_cases e : ∀ i ≤ M, m (j + i) ≤ δ * m j
    · exact ⟨j, le_rfl, by omega, e⟩
    push Not at e
    obtain ⟨i, e1, e2⟩ := e
    obtain ⟨j', c, c'⟩ := ih (j + i) (a.trans_le (by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ e2.le)) (by omega)
    exact ⟨j', by omega, c'⟩

theorem w247121 : w311822 := fun δ h2 h => by
  have d := fun n => (h n).some
  have : ∀ n, ∃ j, n ≠ 0 → Nat.log δ n ≤ j ∧ j + Nat.log δ n ≤ 2 * (d n).J ∧
      ∀ i ≤ Nat.log δ n, (d n).C.m (j + i) ≤ δ * (d n).C.m j := fun n => by
    rcases eq_or_ne n 0 with rfl | n0
    · exact ⟨0, fun e => (e rfl).elim⟩
    have p : ∀ j, 0 < (d n).C.m j := fun j => (w478944.v780494 ((d n).C.C j)).v585129
    have a : Nat.log δ n + Nat.log δ (d n).D * n ≤ (d n).J := (Nat.pow_le_pow_iff_right h2).1 (le_trans (by
      rw [pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_log_le_self δ n0)
        (Nat.pow_le_pow_left (Nat.pow_log_le_self δ (Nat.one_le_iff_ne_zero.1 (d n).v207317)) n)) (d n).w641148)
    have b := Nat.mul_le_mul_left (Nat.log δ (d n).D) (Nat.log_le_self δ n)
    exact (w126701 (T := 2 * (d n).J) (M := Nat.log δ n) h2 p (fun j e => (d n).C.le j (by omega)) (Nat.log δ (d n).D + 1) (Nat.log δ n)
      ((Nat.lt_pow_succ_log_self h2 _).trans_le (Nat.le_mul_of_pos_right _ (p _))) (by rw [Nat.succ_mul]; omega)).imp
        fun _ e _ => e
  choose j hj using this
  let S : v623521 δ := ⟨h2, d, j, fun i => (w399698 (δ ^ i)).mono fun n e => by
    have := Nat.le_log_of_pow_le h2 e
    obtain ⟨a, b, c⟩ := hj n ((Nat.pow_pos (by omega)).trans_le e).ne'
    exact ⟨by omega, by omega, c i this⟩⟩
  exact ⟨S, S.w242012 (e' := fun _ => δ) (by omega) (.of_forall fun _ => rfl) fun n => (d n).f.v207258⟩

end w901613.w546555
