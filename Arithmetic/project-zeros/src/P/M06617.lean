module

public import P.M74690

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w462039

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.v193216.w774468 w920300.v173046

variable {w : w883580.w178017} {Γ : Type} [Fintype Γ]

theorem w172659 {Θ : Type} (f : Γ → Θ) (n : ℕ) (X : w131897 → Γ) :
    (v113546 (fun _ => w223211 (w := w) 1 f) n).Y X = (n : ℝ≥0) • w851296 w.A.tow058570 (fun o => f (X o)) := by
  induction n with
  | zero =>
    show (0 : w.A.M.F) = ((0 : ℕ) : ℝ≥0) • w851296 w.A.tow058570 (fun o => f (X o))
    rw [Nat.cast_zero, w903466.zero_smul']
  | succ n ih =>
    show (v113546 (fun _ => w223211 (w := w) 1 f) n).Y X ⊞₂ (w223211 (w := w) 1 f).Y X = _
    rw [ih, w885705, w357961.w903466.w224828]
    push_cast
    rfl

theorem w758211 {Θ : Type} (T : Γ → Θ) (r : ℕ) (ρ₀ : ℝ≥0) :
    w623087 (add (v113546 (fun _ => w223211 (w := w) 1 T) r) (w223211 ρ₀ T)) (w968287 ((r : ℝ≥0) + ρ₀) T) 0 := by
  intro X _
  show dist ((v113546 (fun _ => w223211 (w := w) 1 T) r).Y X ⊞₂ (w223211 (w := w) ρ₀ T).Y X)
    (((r : ℝ≥0) + ρ₀) • w851296 w.A.tow058570 fun o => T (X o)) ≤ 0
  rw [w172659, w885705, w357961.w903466.w224828, dist_self]

end w920300.v173046.w462039
