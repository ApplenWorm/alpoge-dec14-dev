module

public import P.M24480
public import P.M42479

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w381602
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.v349236.w785909

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w612520 (S : w923560) {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (hq : q ≤ S.Ω)
    (X : w131897 → w778835 D q) (hX : w369767 X) :
    ∃ Lt : w673210 S D, v780494 (fun o => ∃ j, (Lt.w110366 o j).val ≠ (X o j).val) ≤
      Fintype.card D * ((S.Ω : ℝ) - q) / S.Ω := by
  obtain ⟨Θ, _, W, f, w300802, hf, hpr⟩ := w920300.v476373.w681604 hq X hX
  obtain ⟨w820043, w904687, w952469⟩ := w264918
    (w778835 D S.w211167 × ((j : Fin S.r) → w778835 D (S.N (j + 1))) × (Fin S.r → w778835 D S.w245590)) (Loc.v908891 w300802.1 w300802.2.1)
  have hI : Indep (fun o => f (X o) (W o)) w820043 :=
    w952469.symm.mono (fun ω ω' h => by
      simp only [v908891, Prod.mk.injEq] at h
      rw [h.1, h.2]) (w063112.w656511 w820043)
  exact ⟨⟨fun o => f (X o) (W o), fun o => (w820043 o).1, fun o => (w820043 o).2.1, fun o => (w820043 o).2.2,
    w250976.mpr ⟨hf, w904687, hI⟩⟩, hpr⟩

end w920300.w541013.w381602

end
