module

public import P.M91504
public import P.M85948

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w295242
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w945056 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (q : ι → ℕ)
    [∀ i, NeZero (q i)] (X : ∀ i, w131897 → w778835 E.w.D (q i)) (hX : E.w295295 X) :
    ∃ (D : ∀ i, w131897 → w778835 E.w.D (E.P ^ r)) (H : ∀ i, w131897 → w778835 E.w.D (E.w430760 r)),
      w369767 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) := by
  obtain ⟨W, hW⟩ := w920300.w541013.w200861.w009327
    (Θ := (ι → w778835 E.w.D (E.P ^ r)) × (ι → w778835 E.w.D (E.w430760 r))) (fun ω i => X i ω) hX
  exact ⟨fun i ω => (W ω).1 i, fun i ω => (W ω).2 i, hW⟩

end w920300.w541013.w295242

end
