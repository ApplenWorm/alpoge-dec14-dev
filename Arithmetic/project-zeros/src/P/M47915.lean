module

public import P.M03453
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w870916

open w883580 w357961 w920300.v477383

variable {w : w883580.w178017}

theorem w862392 {β : ℝ} {r : ℕ} (l : Fin (w021946 β r + 1)) : w398373 β r l ≤ 1 := by
  unfold w398373
  have hle : w021946 β r - (l : ℕ) + r ≤ w288658 β r := by unfold w288658; omega
  rcases Nat.eq_zero_or_pos (w288658 β r) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hle

theorem w239069 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q] [NeZero q]
    {ξ : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => Q)} {y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : Le w961946 ξ y δ) :
    Le w961946 (v640107 (β := β) ξ) (v640107 (β := β) y) (δ * Real.sqrt (w021946 β r + 1)) := by
  have hl : ∀ l : Fin (w021946 β r + 1), Le w961946 (ξ.smul (w398373 β r l)) (y.smul (w398373 β r l)) δ := by
    intro l
    refine v477383.w879698 (v477383.w196144 h _) ?_
    have h1 : ((w398373 β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast w862392 l
    have h0 : (0 : ℝ) ≤ w398373 β r l := (w398373 β r l).2
    nlinarith
  have hc := v477383.w522502 (v477383.w854150 (v477383.w361091 hl) (v477383.w546029 (w379188 (Φ := Φ) (β := β) (r := r) q)))
    (w379188 (Φ := Φ) (β := β) (r := r) Q)
  refine v477383.w879698 hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf


end w920300.v468098.w870916
