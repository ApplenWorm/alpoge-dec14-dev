module
public import P.M58192
public import P.M17638
public import P.M19283
public import P.M78606

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w028828

theorem w861459 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (w388578 w989692 : ι → ℕ) [∀ i, NeZero (w388578 i)]
      [∀ i, NeZero (w989692 i)] (X : ∀ i, w131897 → w778835 E.w.D (w388578 i)) (D : ∀ i, w131897 → w778835 E.w.D (w989692 i))
      (H : ι → w131897 → w778835 E.w.D (E.w430760 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ w388578 i) → (∀ i, E.P ^ r ∣ w989692 i) → (∀ i, w989692 i * E.Υ ≤ w388578 i) → (∀ i, w388578 i * E.Υ ≤ E.top) →
      w369767 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      w369767 (v908891 (fun ω i => w621177.w073079 E G r D H i ω) (fun ω i => w621177.w042137 (X i) (D i) ω)) ∧
      (∀ i, v780494 (fun o => E.w.w623945 1 (w621177.w453209 E G (w621177.w073079 E G r D H)
          (fun l => w621177.w042137 (X l) (D l)) i) o ≠
          1 * E.w.w623945 1 (w621177.w073079 E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * w136914 (E.w.v072991 1) (w621177.w042137 (X l) (D l) o)) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i, w778835 E.w.D (w388578 i))) ≤ E.sc.T ^ 2 := by
  intro κ
  obtain ⟨c₁, h₁⟩ := w544518.w348164 (L := L) κ
  obtain ⟨c₂, h₂⟩ := w354751.w741055 (L := L) κ
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ r G w388578 w989692 _ _ X D H hι hr hG w557112 hX hD w814094 hqX hU
  exact ⟨w401491.w733309 E r G w388578 w989692 X D H hr w557112 hD hU,
    h₁ E (hE.mono (le_max_left _ _)) r G w388578 w989692 X D H hι hr hG w557112 hX hD w814094 hqX hU,
    h₂ E (hE.mono (le_max_right _ _)) w388578 hι hqX⟩

end w028828

end w920300.w541013

end
