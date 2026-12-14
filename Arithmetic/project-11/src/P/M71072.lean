import P.M09895

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w895625
open w439130 w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

class v074912 where
  sz : ℕ → ℕ
  w641148 : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  w623496 : ℕ → ℕ → ℕ → ℕ
  w521024 : ∀ d n M, w623496 d n M ≤ w424983 d n M

variable [v074912]

abbrev w095908 (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (v074912.sz k)) × (Fin s → Fin (k * k * v074912.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def w300870 (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := v074912.w623496 (Fintype.card ι) n
    (v823908.w310640 k s)
def w978196 {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (w300870 ι n s k + 1))
    (m : ι) : Fin (v823908.w300870 ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (v074912.w521024 _ _ _))

section w462499
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure w949130 : Prop where
  le : s ≤ k
  pos : 0 < v823908.w004386 k s
  count : v823908.w204082 k s s / v074912.sz k < (v823908.w004386 k s / 2) ^ Fintype.card (v973332
      (v823908.w651953 ι κ φ n s))
  theta : 3 ≤ v823908.w004386 k s * v074912.sz k
  w623496 : w300870 ι n s k < v074912.sz k
  log : (k + 1 : ℝ) * Real.log ((v823908.w892680 (Fintype.card ι) n k s + 2) *
      (k + 1)) + 2 ≤ v823908.w929299 k / k * v074912.sz k
  w395860 : (k + 2) ^ s * ((1 + (w300870 ι n s k + 1) ^ Fintype.card ι) + 4) ≤ v074912.sz k

variable {ι κ φ s k}
def w523261 (x : w095908 ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) /
    (v074912.sz k : ℝ≥0)
def w629505 (x : w095908 ι φ s k) : v823908.w988133 ι κ φ s → ℝ≥0
  | .inl l => w523261 x l
  | .inr (.inr (.inr (.inl (_, l)))) => w523261 x l
  | _ => 1
def w862382 (x : w095908 ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (v074912.sz k : ℝ)

variable (κ)
open Classical in
def w140159 (i : Fin s) : w689164 (w667447 (v823908.w988133 ι κ φ s) (v823908.v819083 ι s
    (v823908.w300870 ι n s k))) :=
  .v350108 (.atom (.t (.inr (.inr (i,
      fun _ => 0))) (v823908.w692926 κ i) (2 * v823908.w004386 k s)))
    ((Finset.univ : Finset (ι → Fin (w300870 ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, w978196 g))) (v823908.w692926 κ i) (2 * v823908.w004386
          k s)))

open Classical in
def w479210 (x : w095908 ι φ s k) (i : Fin s) : v823908.w988133 ι κ φ s → ℝ≥0 := fun l =>
    if l ∈ v823908.w692926 κ i then w629505 x l else 0

open Classical in
def w055378 (x : w095908 ι φ s k) (i : Fin s) (Pre : w689164 (w667447 (v823908.w988133 ι κ φ s)
    (v823908.v819083 ι s
    (v823908.w300870 ι n s k)))) :
    v922959 (v823908.w988133 ι κ φ s) (v823908.v819083 ι s (v823908.w300870 ι n s k)) where
  z := .inr (.inl i)
  T := v823908.w692926 κ i
  θ := v823908.w004386 k s
  ω := w479210 κ x i
  γ := v823908.w051713 k s (i + 1) (w862382 x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := v823908.w770292 k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ w140159 κ n i ⊓ v823908.w534803 κ n }

def w661823 (x : w095908 ι φ s k) : ℕ → w689164 (w667447 (v823908.w988133 ι κ φ s)
    (v823908.v819083 ι s (v823908.w300870 ι n s k)))
  | 0 => v823908.w534803 κ n
  | j + 1 => if h : j < s then w661823 x j ⊓ (w055378 κ n x ⟨j, h⟩ (w661823 x j)).K (.inl
      ()) else w661823 x j

def w988748 (x : w095908 ι φ s k) (i : Fin s) : w689164 (w667447 (v823908.w988133 ι κ φ s)
    (v823908.v819083 ι s
    (v823908.w300870 ι n s k))) :=
  (w055378 κ n x i (w661823 κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def w462499 (x : w095908 ι φ s k) : w673368 where
  ι := v823908.w988133 ι κ φ s
  V := v823908.v819083 ι s (v823908.w300870 ι n s k)
  fin := inferInstance
  dec := v823908.w608255 ι κ φ s
  k := v074912.sz k
  n := n
  dep := v823908.w651953 ι κ φ n s
  τ := w629505 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => w055378 κ n x i (w661823 κ n x i)
end w462499

end w403962.w895625
