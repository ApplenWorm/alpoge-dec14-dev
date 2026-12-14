module

public import P.M91504
public import P.M87635

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w964170
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w464261 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (a s : w354910 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → w354910.w662836 E.g m a → w354910.w662836 E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ τ j μ, a τ j μ ≤ s τ j μ) → E.w328791 m r (E.Z ^ k')⁻¹ s → E.v886155 m r E.top →
      ∀ (D D' A : w131897 → w778835 E.w.D E.top) (W : w131897 → w778835 E.w.D (E.w430760 E.υ)),
        w369767 D → w369767 (v908891 W D') → w369767 A → v780494 (fun ω => E.v163401 r D ω ≠ E.v163401 r D' ω) ≤ E.sc.τ / 8 →
        v780494 (fun ω => E.w.w623945 1 A ω ≠ E.w.w623945 1 W ω + 1 * E.w.w623945 1 D' ω) ≤ E.sc.τ / 8 →
        w979548 m a a - (E.Z ^ k)⁻¹ ≤ w530770 (E.v153280 a (E.w430760 E.υ) W ⊞₂ E.v153280 s E.top D) (E.v153280 a E.top A) := by
  exact w198183

end w920300.w541013.w964170

end
