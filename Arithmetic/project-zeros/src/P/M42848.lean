module

public import P.M48366
public import P.M08298
public import P.M19271
public import P.M54249
public import P.M94734
public import P.M26091
public import P.M14974

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w184827

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.v477383

variable {w : w883580.w178017}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w349651 (x : w.A.M.F) : dist x 0 = w225675 x := by
  have h := w903466.v758105 x (0 : w.A.M.F)
  rw [w196176.2 rfl, w087532] at h
  have h' : dist x 0 ^ 2 = w225675 x ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg (w603083 _) two_ne_zero).1 h'

theorem w360730 {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (y : w889322 w (∀ α, ZMod (q α))) {M : ℝ} (hy : ∀ X : w131897 → ∀ α, ZMod (q α), w369767 X → w225675 (y.Y X) ≤ M)
    {X : w131897 → ∀ α, ZMod (q' α)} (hX : w369767 X) : w225675 ((v243971 1 q' y).Y X) ≤ M := by
  obtain ⟨A, hA, w611673⟩ := w264918 (∀ α, ZMod (q α)) hX.1
  have w493827 : w369767 (v908891 X A) := w250976.2 ⟨hX, hA, w611673.symm⟩
  have w899075 : w369767 (v908891 A X) := w250976.2 ⟨hA, hX, w611673⟩
  have w800729 : w369767 (v908891 (fun o => w961946 (A o) (X o)) X) :=
    w369767.w381272 w899075 (fun d => Equiv.addRight (fun α => ((d α).val : ZMod (q α))))
  have hB : w369767 (fun o => w961946 (A o) (X o)) := (w250976.1 w800729).1
  have w651705 : w831599 X ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 A) = 0 :=
    w920300.v476208.w512242 w.A.tow058570 hX.1 hA.1 w611673.symm (w518011 (A := w.A) w133885) (w662499.w918122 X) 1
  have w573381 : (v243971 1 q' y).Y X =
      w831599 X (y.Y (fun o => w961946 (A o) (X o)) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 A) := by
    show (push (w690944 1 q' y)).Y X = _
    rw [w870069 _ X A w493827]
    rfl
  have w046396 : dist (y.Y (fun o => w961946 (A o) (X o)) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 A)
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 A) ≤ dist (y.Y (fun o => w961946 (A o) (X o))) 0 := by
    have h := w357961.w903466.w933315 (y.Y (fun o => w961946 (A o) (X o))) ((1 : ℝ≥0) • w851296 w.A.tow058570 A)
      (0 : w.A.M.F) ((1 : ℝ≥0) • w851296 w.A.tow058570 A)
    rwa [dist_self, add_zero] at h
  have hd : dist ((v243971 1 q' y).Y X) 0 ≤ w225675 (y.Y (fun o => w961946 (A o) (X o))) := by
    rw [w573381, ← w651705]
    refine (v155653.w646289 X _ _).trans (w046396.trans (le_of_eq ?_))
    exact w349651 _
  rw [← w349651]
  exact hd.trans (hy _ hB)

end w920300.w648824.w184827
