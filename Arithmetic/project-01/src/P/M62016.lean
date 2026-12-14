import Mathlib
set_option autoImplicit false

namespace w675311.E.w399778

theorem v828609 {V K : Type} [Fintype V] [Zero K] (d : ℕ) (a : Bool → (V →₀ ℕ) → K) (h : ∀ b α, a b α ≠ 0 → ∀ q, α q ≤ d) :
    ∃ (T : ℕ) (y : Fin T → K), T ≤ 2 * (d + 1) ^ Fintype.card V ∧ (∀ b α, a b α = 0 ∨ ∃ i, y i = a b α) ∧
      ∀ i, ∃ b α, y i = a b α := by
  classical
  let e := Fintype.equivFin (Bool × (V → Fin (d + 1)))
  refine ⟨_, fun i => a (e.symm i).1 (Finsupp.equivFunOnFinite.symm fun q => (e.symm i).2 q), by simp,
    fun b α => or_iff_not_imp_left.2 fun n => ⟨e (b, fun q => ⟨α q, Nat.lt_succ_of_le (h b α n q)⟩), by simp⟩,
    fun i => ⟨_, _, rfl⟩⟩

theorem size {s N d σ : ℕ} (a : s ≤ σ) (b : N ≤ σ) (c : d ≤ σ) :
    2 * (d + 1) ^ Fintype.card (Fin (s + 1) × Fin N) ≤ 2 * (σ + 1) ^ ((σ + 1) * σ) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (by omega) b)))

end w675311.E.w399778
