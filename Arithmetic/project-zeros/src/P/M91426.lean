module

public import P.M79877
import P.M10674
import P.M68071
import P.M67268
import P.M59184

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w017958.w052066

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w230705 (E : w541013 L) {r q : ℕ} [NeZero q] (σ : ℕ → ℝ) {s : ℝ} (w732630 : ∀ j, 0 ≤ σ j)
    (hσ : ∀ j, σ j ≤ s) (X : w131897 → w778835 E.w.D q) (hX : w369767 X) :
    w225675 (E.v911147 σ r X) ≤ r * s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
  have hs0 : 0 ≤ s := (w732630 0).trans (hσ 0)
  have hF : ∀ j : ℕ, w225675 (w851296 E.w.W (E.v163401 (j + 1) X)) ≤ Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    have w990265 : w704569 (E.v163401 (j + 1) X) X := by
      intro ω ω' h
      have e1 : E.v163401 (j + 1) X ω = E.v163401 (j + 1) (fun _ => X ω) ω := rfl
      have e2 : E.v163401 (j + 1) X ω' = E.v163401 (j + 1) (fun _ => X ω') ω := rfl
      rw [e1, e2, h]
    have hsq : w225675 (w851296 E.w.W (E.v163401 (j + 1) X)) ^ 2 ≤ Fintype.card E.w.D * Real.log q := by
      rw [w761826 (hX.1.w966344 w990265)]
      refine (w899499 hX.1 w990265).trans_eq ?_
      rw [hX.H, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  have hw : ∀ j : ℕ, (((σ j - σ (j + 1)).toNNReal : ℝ≥0) : ℝ) ≤ s := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (by linarith [hσ j, w732630 (j + 1)]) hs0
  have w046396 : ∀ (l : List ℕ) (u : ℕ → E.w.W.M.F),
      w225675 ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun j => w225675 (u j)).sum := by
    intro l u
    induction l with
    | nil => simp [w225675]
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (w181844.w342624 _ _).trans (add_le_add le_rfl ih)
  have w220495 : ∀ j : ℕ, w225675 ((σ j - σ (j + 1)).toNNReal • w851296 E.w.W (E.v163401 (j + 1) X)) ≤
      s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    rw [w889675]
    exact mul_le_mul (hw j) (hF j) dist_nonneg hs0
  unfold w541013.v911147 w381257
  refine (w046396 _ _).trans ?_
  rw [Finset.sum_map_toList (s := Finset.range r) (f := fun j => w225675 ((σ j - σ (j + 1)).toNNReal •
    w851296 E.w.W (E.v163401 (j + 1) X)))]
  refine (Finset.sum_le_sum fun j _ => w220495 j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

end w920300.w017958.w052066

end
