module
public import P.M15920
import P.M74183
import P.M70893

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w983074
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w599980 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : Option ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z : ι, w131897 → w778835 E.w.D (q (some z))) (hX : E.w295295 X) :
    ∃ X' : ∀ z, w131897 → w778835 E.w.D (q z), E.w295295 X' ∧ ∀ z, X' (some z) = X z := by
  have w512847 : Loc (fun o (z : ι) => X z o) := hX.1
  obtain ⟨W, hW, w067157⟩ := w264918 (w778835 E.w.D (q none)) w512847
  have w286148 : w369767 (v908891 W (fun o (z : ι) => X z o)) := w250976.2 ⟨hW, hX, w067157⟩
  have h := w063112.w523873 w286148 (Equiv.piOptionEquivProd (β := fun z => w778835 E.w.D (q z))).symm
  exact ⟨fun z o => (Equiv.piOptionEquivProd (β := fun z => w778835 E.w.D (q z))).symm (W o, fun z => X z o) z,
    h, fun z => rfl⟩

theorem w775027 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ) [∀ z, NeZero (q z)]
    (X : ∀ z, w131897 → w778835 E.w.D (q z)) (hX : E.w295295 X) (x : ι) :
    E.w295295 (fun z : {z // z ≠ x} => X z.1) := by
  have h := w063112.w523873 hX (Equiv.piEquivPiSubtypeProd (fun z => z ≠ x) (fun z => w778835 E.w.D (q z)))
  exact w063112.w812984 (E := fun o (z : {z // z ≠ x}) => X z.1 o)
    (E' := fun o (z : {z // ¬ z ≠ x}) => X z.1 o) h

theorem w922328 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, w131897 → w778835 E.w.D (q z)) : E.w295295 X := by
  refine ⟨⟨∅, fun _ _ _ => funext fun i => isEmptyElim i⟩, fun c => ?_⟩
  have hc : ∀ ω : w131897, (fun i => X i ω) = c := fun ω => funext fun i => isEmptyElim i
  simp [v780494, hc]

end w920300.w541013.w983074

end
