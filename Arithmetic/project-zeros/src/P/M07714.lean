module

public import P.M75473
public import P.M95214
public import P.M41576
public import P.M89781
public import P.M44888
public import P.M52545

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w153456

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem w862392 (l : Fin (w021946 β r + 1)) : w398373 β r l ≤ 1 := by
  unfold w398373 w288658
  rcases Nat.eq_zero_or_pos (w021946 β r + 2 * r) with h | h
  · rw [h, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (show w021946 β r - (l : ℕ) + r ≤ w021946 β r + 2 * r by omega)

theorem w612773 {Q : ℕ} [NeZero Q] (F : Φ × Fin (r + 1) → w889322 w (ZMod Q))
    (X : w131897 → w386538 Φ β r → ZMod Q) (hX : w369767 X) :
    (v640107 (β := β) (w889322.v361912 F)).Y X =
      (w889322.v361912 fun x : w386538 Φ β r => w889322.smul (w398373 β r x.2) (F x.1)).Y X := by
  classical
  obtain ⟨hU, hI⟩ := (w834876 (E := fun x o => X o x)).1 hX
  obtain ⟨ℒ, w900957, hsub, -, -⟩ := w895519 hI
    (𝒦 := fun x => {y | ∃ a b : ℝ≥0, y = a • (F x.1).Y (fun o => X o x) ⊞₂ b • (0 : w.A.M.F)})
    (fun x => w717349 _ _) (by
      rintro x y ⟨a, b, rfl⟩
      rw [w903466.v171606, w360789]
      exact ⟨w521195.smul (w518011 ((F x.1).mean _ (hU x))) a,
        (w140289 _).1.smul a _ ((F x.1).fix _ (hU x))⟩)
  have hu : ∀ x : w386538 Φ β r, w398373 β r x.2 • (F x.1).Y (fun o => X o x) ∈ ℒ := fun x =>
    hsub x ⟨w398373 β r x.2, 0, by rw [w903466.v171606, w360789]⟩
  show w381257 Finset.univ (fun l => w398373 β r l • w381257 Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
    w381257 Finset.univ fun x : w386538 Φ β r => w398373 β r x.2 • (F x.1).Y fun o => X o x
  rw [w279415 w900957 _ hu]
  exact w660159 fun l _ => w883580.w024786 _ _ _

end w920300.v468098.w153456
