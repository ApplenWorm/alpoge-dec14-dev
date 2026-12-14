module

public import P.M22798
public import P.M31066

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w600616
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v476373

variable {D : Type} [Fintype D] [DecidableEq D]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L}

theorem w083247 {q : ℕ} [NeZero q] (X : w131897 → w778835 w.D q) {Δ : Type} [Fintype Δ] (Z : w131897 → Δ)
    (hXZ : w369767 (v908891 X Z)) (w568087 : Δ → 𝓞 L) {w732326 : ℕ} (hB : ∀ δ, w154501 (w.v072991 1) (w568087 δ) ≤ w732326) :
    w369767 (v908891 (w.w425505 1 X (w568087 ∘ Z)) Z) ∧
      v780494 (fun o => w.w623945 1 (w.w425505 1 X (w568087 ∘ Z)) o ≠ w.w623945 1 X o + w568087 (Z o)) ≤ Fintype.card w.D * w732326 / q := by
  obtain ⟨hX, w512847, w654951⟩ := w250976.mp hXZ
  have hs := Indep.w381272 hX w654951 fun δ => Equiv.addRight (w909024 (w.v072991 1) q (w568087 δ))
  refine ⟨w250976.mpr ⟨hs.1, w512847, hs.2⟩, ?_⟩
  exact w155340 (w.v072991 1) hX (t := fun o => w568087 (Z o))
    (w654951.mono (w063112.w656511 X) fun _ _ h => congrArg w568087 h) fun o => hB (Z o)

end w920300.v476373.w600616

end
