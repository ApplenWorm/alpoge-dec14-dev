module

public import P.M15920
public import P.M27407
public import P.M61841

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w393536
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w400448 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q q' : ι → ℕ) [∀ z, NeZero (q z)]
      [∀ z, NeZero (q' z)] (X : ∀ z, w131897 → w778835 E.w.D (q z)), (∀ z, E.v886155 m r (q z)) →
      (∀ z, E.v886155 m r (q' z)) → E.w295295 X →
      ∃ X' : ∀ z, w131897 → w778835 E.w.D (q' z), E.w295295 X' ∧
        ∀ z, v780494 (fun o => E.v163401 r (X z) o ≠ E.v163401 r (X' z) o) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := w973499.w718779 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι _ _ m r q q' _ _ X hS hS' hX
  choose Θ w105389 w257762 f hf using fun z => hc E hE m r (q z) (q' z) (hS z) (hS' z)
  letI : ∀ z, Fintype (Θ z) := w105389
  haveI : ∀ z, Nonempty (Θ z) := w257762
  obtain ⟨W, w300802, hout⟩ := w229156.w823588 Θ f (fun z => (hf z).1) X hX
  refine ⟨fun z o => f z (X z o) (W z o), hout, fun z => (hf z).2 (X z) (W z) ?_⟩
  exact (w834876.mp w300802).1 z

end w920300.w541013.w393536

end
