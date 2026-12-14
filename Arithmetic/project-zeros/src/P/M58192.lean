module
public import P.M91504

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w621177

def w973883 (E : w541013 L) (j : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - j * E.υ)

instance w953728 (E : w541013 L) (j : ℕ) : NeZero (w973883 E j) :=
  ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def w042137 {D : Type} {q q' : ℕ} (X : w131897 → w778835 D q) (Y : w131897 → w778835 D q') : w131897 → w778835 D q :=
  fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)

def w073079 (E : w541013 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ}
    (D : ∀ i, w131897 → w778835 E.w.D (q i)) (H : ι → w131897 → w778835 E.w.D (E.w430760 r)) : ι → w131897 → w778835 E.w.D E.top :=
  fun i ω j => (((E.w943211 G r D i ω j).val + E.P ^ r * (H i ω j).val : ℕ) : ZMod E.top)

def w453209 (E : w541013 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {q : ι → ℕ}
    (Y : ι → w131897 → w778835 E.w.D E.top) (X : ∀ i, w131897 → w778835 E.w.D (q i)) : ι → w131897 → w778835 E.w.D E.top :=
  fun i ω j => Y i ω j + ∑ l, (G i l : ZMod E.top) * (((X l ω j).val : ℕ) : ZMod E.top)

end w621177

end w920300.w541013

end
