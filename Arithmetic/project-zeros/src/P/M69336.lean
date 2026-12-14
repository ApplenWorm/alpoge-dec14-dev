module
public import P.M49100
public import P.M96641

@[expose] public section

noncomputable section

namespace w920300.v468098.w784141.w408135

open w920300.v468098

theorem w780865 (Φ : Type) [Fintype Φ] (n : ℕ) :
    (Fintype.card (w386538 Φ (1 / 20) n) : ℝ) = Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) := by
  show (Fintype.card ((Φ × Fin (n + 1)) × Fin (w021946 (1 / 20) n + 1)) : ℝ) = _
  rw [Fintype.card_prod (Φ × Fin (n + 1)), Fintype.card_fin]; push_cast; rw [w715980]

theorem w902453 (Φ : Type) [Fintype Φ] [Nonempty Φ] (n h₀ : ℕ) (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (1 : ℝ) ≤ Fintype.card (w949598 Φ (1 / 20) n h₀ × Fin (n + 1)) ∧
    (Fintype.card (w949598 Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) ≤
      Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) * 2 ^ h₀ ∧
    (Fintype.card (Φ × Fin (n + 1)) : ℝ) * (1200 * n + 1) * 2 ^ h₀ ≤
      640000 * Fintype.card (w949598 Φ (1 / 20) n h₀ × Fin (n + 1)) := by
  haveI := w124059 (r := n) hh
  haveI : Nonempty (w949598 Φ (1 / 20) n h₀) := inferInstanceAs (Nonempty (Φ × _))
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hΦ : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have e1 : Fintype.card (w949598 Φ (1 / 20) n h₀) = Fintype.card Φ * Fintype.card (w857495 (1 / 20) n h₀) :=
    Fintype.card_prod Φ (w857495 (1 / 20) n h₀)
  have eL : (Fintype.card (w949598 Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) =
      Fintype.card Φ * Fintype.card (w857495 (1 / 20) n h₀) * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, e1]; push_cast; ring
  have w717726 : (Fintype.card (Φ × Fin (n + 1)) : ℝ) = Fintype.card Φ * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  refine ⟨by exact_mod_cast Fintype.card_pos, ?_, ?_⟩
  · have h1 := w237913 Φ (1 / 20) n h₀
    rw [e1] at h1
    have h2 : (Fintype.card Φ * Fintype.card (w857495 (1 / 20) n h₀) : ℝ) ≤
        Fintype.card Φ * ((w021946 (1 / 20) n + 1) * 2 ^ h₀) := by exact_mod_cast h1
    rw [w715980] at h2
    rw [eL, w717726]
    linarith only [mul_le_mul_of_nonneg_right h2 (by linarith only [w143865] : (0 : ℝ) ≤ n + 1)]
  · have h1 := w449846 (r := n) hh
    push_cast at h1; rw [w715980] at h1
    rw [eL, w717726]
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hΦ (by linarith only [w143865] : (0 : ℝ) ≤ n + 1))]

end w920300.v468098.w784141.w408135
