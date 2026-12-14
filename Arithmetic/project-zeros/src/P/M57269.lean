module

public import P.M26907

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}

namespace w535383

variable (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321)

def w538969 (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) : w231743.w.W.M.F :=
  haveI := w231743.w107780
  w381257 Finset.univ fun ν : Fin w231743.N => R.ℛ.w293067 (w342988 w231743.a₀ (R.S (.inl ν))) w231743.q (X (.inl ν))

def w948307 (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) : w231743.w.W.M.F :=
  haveI := w231743.w107780
  w381257 Finset.univ fun bi : Fin w231743.I × Fin R.v958648 => R.ℛ.w293067 (w342988 w231743.a₀ (R.S (.inr bi))) w231743.q (X (.inr bi))

def w774157 (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q') :
    w131897 → (R.w558414 → w778835 w231743.w.D w231743.q) :=
  fun o k => R.w521003 X w698149 k o

def w486047 (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q') :
    w131897 → (Fin w231743.I → w778835 w231743.w.D (Q ^ R.r')) × (R.w558414 → w778835 w231743.w.D w231743.q) :=
  fun o => ((fun b => w909024 (w231743.w.v072991 1) (Q ^ R.r') (w231743.w.w623945 1 (w698149 b) o)), fun k => R.w521003 X w698149 k o)

def w371869 : ℝ := (w231743.x * (1 + v384309 R.w120706 R.supp))⁻¹

def w214359 : ℝ := min (w371869 R) (w231743.x ^ (-14 : ℝ))

end w535383


end w920300
