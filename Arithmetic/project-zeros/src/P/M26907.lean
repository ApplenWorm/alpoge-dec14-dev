module

public import P.M03686
public import P.M46463
public import P.M53759

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}

namespace w177254

variable (w231743)

def a₀ : ℝ := w231743.h * w231743.x

def w664428 (b : Fin w231743.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := w738418 L w231743.η w231743.w683382 w231743.start w231743.ψ b

def w246276 : ℕ := ⌈w231743.x * Real.log w231743.x ^ 2⌉₊

def w182585 : ℝ := 2 * w231743.x ^ 2 * w231743.a₀

def w226739 (p : v921748 L) : ℝ := w231743.w246276 * w231743.a₀ / (p.1.P : ℕ)

end w177254

def w541013.w933530 (E : w541013 L) (m : ℕ) (s : ℝ) (v : w541013.w556548 L) : Prop :=
  (∀ τ j d, v τ j d ≤ 1) ∧ (∀ τ j d, m ≤ d → v τ j d = 0) ∧ (∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) ∧
    w354910.w662836 E.g m (E.w740982 v) ∧
    ∃ f : w541013.w263970 L, (∀ τ j, f τ j ≤ m) ∧ (∀ τ k μ, E.w740982 v τ k μ ≤ E.v500975 f τ k μ) ∧
      ∀ V, E.w454603 f V ≤ m / 2


namespace w497097

variable (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321)

def w388437 : ℝ := Real.log R.q₀

def v958648 : ℕ := w151171 R.w253013 R.w388437

abbrev w558414 : Type := Fin w231743.N ⊕ (Fin w231743.I × Fin R.v958648)

def w600635 : R.w558414 → Fin w231743.I
  | .inl ν => w231743.w683382 ν
  | .inr bi => bi.1

def S : R.w558414 → (L ≃ₐ[ℚ] L) → ℝ → ℝ
  | .inl ν => fun τ u => w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u
  | .inr bi => w383082 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 bi.1) bi.2

def w514909 (b : Fin w231743.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := w231743.w664428 b + v758983 R.w253013 R.w388437 w231743.sc.n (w231743.w664428 b)

def w654339 (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) : w231743.w.W.M.F :=
  haveI := w231743.w107780
  w381257 Finset.univ fun k => R.ℛ.w293067 (w342988 w231743.a₀ (R.S k)) w231743.q (X k)

def q' : ℕ := Q ^ R.r' * R.q₀ ^ w231743.sc.n

def w521003 (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q') :
    R.w558414 → w131897 → w778835 w231743.w.D w231743.q :=
  fun k => w231743.w.w425505 1 (X k) fun o => -w231743.w.w623945 1 (w698149 (R.w600635 k)) o

def w350316 (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q') : w231743.w.W.M.F :=
  w851296 w231743.w.W fun o => fun k => R.w521003 X w698149 k o

def w141361 : ℝ := Fintype.card R.w558414 * Fintype.card w231743.w.D * Real.log w231743.q

def w367924 (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q') : w231743.w.W.M.F :=
  w851296 w231743.w.W fun o => ((fun b => w909024 (w231743.w.v072991 1) (Q ^ R.r') (w231743.w.w623945 1 (w698149 b) o)), fun k => R.w521003 X w698149 k o)

end w497097

namespace w497097

variable (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321)

instance w816042 : NeZero R.q' := ⟨by
  unfold q'; exact mul_ne_zero (pow_ne_zero _ R.w325845.ne_zero) (pow_ne_zero _ R.w639599.ne_zero)⟩


def w047426 : Finset (v921748 L) := R.supp.filter fun p => K₀ < (p.1.P : ℕ)

def w937470 : Finset (v921748 L) := R.supp.filter fun p => (p.1.P : ℕ) = Q



def w131330 (p : v921748 L) (hp : p ∈ R.supp) (v : Fin w231743.I → w541013.w556548 L) (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q)
    (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q') : w231743.w.W.M.F :=
  w381257 Finset.univ (fun b => (R.v807956 p hp).A • R.ℛ.w293067 ((R.v807956 p hp).w740982 (v b)) R.q' (w698149 b)) ⊞₂
    (w231743.w226739 p).toNNReal • R.w350316 X w698149

def w378991 (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q') : w231743.w.W.M.F :=
  w231743.w182585.toNNReal • R.w367924 X w698149

def w147888 (p : v921748 L) (hp : p ∈ R.supp) (b : Fin w231743.I) : w541013.w263970 L := fun τ j =>
  ∑ k ∈ Finset.univ.filter (fun k => R.w600635 k = b), (R.v807956 p hp).flat w231743.a₀ (R.S k) τ j

def w903134 (X : R.w558414 → w131897 → w778835 w231743.w.D w231743.q) (w698149 : Fin w231743.I → w131897 → w778835 w231743.w.D R.q') : Prop :=
  haveI := w231743.w107780
  w369767 fun o => ((fun k => X k o), fun b => w698149 b o)

end w497097

namespace w497097

variable (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321)

def w361913 : Finset R.supp := R.supp.attach.filter fun p => K₀ < (p.1.1.P : ℕ)

def w002556 : Finset R.supp := R.supp.attach.filter fun p => (p.1.1.P : ℕ) = Q

abbrev L' (p : R.supp) : w541013 L := R.v807956 p.1 p.2

end w497097

end w920300
