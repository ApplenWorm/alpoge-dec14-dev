module

public import P.M98452
public import P.M98193

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w376736
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w327181 (w : w178017 L) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, w849085 n (A i)) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o i => E i o) {Γ : Type}
    {Z : w131897 → Γ} (w478534 : Indep (fun o i => E i o) Z) :
    w530770 (w851296 (w.A.res P) Z) (w.v886128.v896483 P n A E) = 0 := by
  have w266278 : w.v886128.v896483 P n A E =
      (w.v886128.core P).v133105 (w883580.Cone.v896483 (w.v886128.sys P hP) n A fun o i => E i o) := by
    unfold w883580.w178017.v896483 w883580.Cone.v896483
    simp only [w883580.w178017.v439092, dif_pos hP]
    exact (w357961.w080701.w910652.w297091 _ _ _ _).symm
  rw [w266278]
  show w530770 (w851296 (w.v886128.A.res P) Z) _ = 0
  rw [← (w.v886128.core P).w740514 w478534.2.1, ((w.v886128.core P).w870966 _ _).1, w044525]
  have w894767 := w883580.Cone.w339247 (w.v886128.sys P hP) hA
  exact w145035 w478534 (w894767.w252960 _ hE) (w883580.Cone.w320221 (w.v886128.sys P hP) hA hE) (w866599 w478534.2.1)

end w920300.v476373.w376736
