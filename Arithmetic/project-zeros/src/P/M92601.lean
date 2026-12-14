module

public import P.M98809
public import P.M10057

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v493898.w189320

open w357961 w357961.w080701 w903466 w920300.v493898

variable {K : Type} [Field K] {W : w058570 K} (c : Core W)

theorem w660924 {Γ : Type} {B : w036615} {G : w131897 → Γ} (hB : B.Is G) (hG : Loc G) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.v133105 (v815277 c.W' B ϱ y) = v815277 W B ϱ (c.v133105 y) := by
  simp only [v815277, c.w046540, c.w460046, w036615.v480196, c.w436187, w883580.w847150 c B.I,
    w036615.Is.top (W := c.W') hB, w036615.Is.top (W := W) hB, c.w740514 hG]

theorem w699709 {r : ℕ} (B : Fin (r + 1) → w036615) {Γ : Fin (r + 1) → Type} {G : ∀ l, w131897 → Γ l}
    (hB : ∀ l, (B l).Is (G l)) (hG : ∀ l, Loc (G l)) (ϱ : ℝ≥0) (y : c.W'.M.F) :
    c.v133105 (w444045 c.W' B ϱ y) = w444045 W B ϱ (c.v133105 y) := by
  unfold w444045
  generalize (List.finRange (r + 1)).reverse = l
  induction l generalizing y with
  | nil => rfl
  | cons k l ih => simp only [List.foldl]; rw [ih, w660924 c (hB k) (hG k)]

end w920300.v493898.w189320
