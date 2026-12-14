import P.M60241

namespace w823596

def v692636 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

theorem w177381 {Φ : ℕ → ℕ} (h : Computable Φ) : ∃ Ψ, v692636 Ψ ∧ ∀ m n, m ≤ n → Φ m ≤ Ψ n := by
  let Ψ (n : ℕ) : ℕ := Nat.rec (Φ 0 + 1) (fun n x => x + Φ (n + 1) + 1) n
  have s (n) : Ψ (n + 1) = Ψ n + Φ (n + 1) + 1 := rfl
  have m : Monotone Ψ := monotone_nat_of_le_succ fun n => by rw [s]; omega
  refine ⟨Ψ, ⟨Computable.nat_rec .id (.const _) (h := fun _ x => x.2 + Φ (x.1 + 1) + 1)
    (show Computable fun y : ℕ × ℕ × ℕ => y.2.2 + Φ (y.2.1 + 1) + 1 by fun_prop), m, fun n => ?_⟩,
    fun a n e => le_trans ?_ (m e)⟩
  · induction n with
    | zero => exact Nat.succ_pos _
    | succ n ih => rw [s]; omega
  · cases a
    · exact Nat.le_succ _
    · rw [s]; omega

theorem v692636.comp {Φ Ψ : ℕ → ℕ} (h : v692636 Φ) (k : v692636 Ψ) : v692636 (Φ ∘ Ψ) ∧ ∀ n, Φ n ≤ Φ (Ψ n) ∧ Ψ n ≤ Φ (Ψ n) := by
  exact ⟨⟨h.1.comp k.1, h.2.1.comp k.2.1, fun n => (k.2.2 n).trans (h.2.2 _)⟩,
    fun n => ⟨h.2.1 (k.2.2 n).le, (h.2.2 _).le⟩⟩

theorem w186034 : v692636 fun n => ((n + 2) ^ (n + 2) ^ (n + 2)).factorial := by
  refine ⟨by fun_prop, fun a b e => Nat.factorial_le ?_, fun n => lt_of_lt_of_le ?_ (Nat.self_le_factorial _)⟩
  · gcongr <;> omega
  · exact lt_of_lt_of_le (by omega) (Nat.le_self_pow (by positivity) _)

end w823596
