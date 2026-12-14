import P.M56484
import P.M57832
import P.M61107

open Filter Topology
open scoped NNReal
noncomputable section
namespace w439130.G
open w357961 w357961.w075803
open w357961.w560388 (w689164 w213904 w816080)

section w257812
variable {ι : Type} (dep : ι → ℕ)

abbrev w036615 : Type := w560388.w846893.v973332 dep

def w036615.v153197 {dep : ι → ℕ} (β : w036615 dep) : ι := β.1.1

def w036615.v879376 {dep : ι → ℕ} (β : w036615 dep) : ℕ := β.1.2

abbrev w536022 : Type := w036615 dep × Bool

def v099498 {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : w536022 dep → M) : w536022 dep → M
  | (β, false) => E (β, false) + y (w036615.v153197 β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : w036615 dep → ℝ≥0) : w536022 dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = w036615.v879376 q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def o097893 [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : w036615 dep => w036615.v153197 β ∈ T).card

structure v995607 (V : Type) where
  y : V
  s : w036615 dep → ℝ≥0
  t : w036615 dep → ℝ≥0
  β : ℝ

variable {dep}

def v995607.map {V V' : Type} (f : V → V') (x : v995607 dep V) : v995607 dep V' := ⟨f x.y, x.s, x.t, x.β⟩

def w616971 [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p}
    {n : ℕ} (ζ : w075803.w745122 W n) (E : w536022 dep → w080701.w131897 → ZMod (p ^ n)) (σ : ℝ)
    (x : v995607 dep (ι → ZMod (p ^ n))) : W.M.Sub Unit :=
  (ζ (v099498 dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def w984794 {V V' : Type} (f : V → V') : w667447 ι V → w667447 ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace w816080
variable (dep) (s : w816080) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]

def w907786 (β : w036615 dep) (α : ℝ) : v995607 dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩

def v036057 (ω : ι → ℝ≥0) (γ : ℝ) : v995607 dep V := ⟨0, 0, fun β => ω (w036615.v153197 β), γ * s.N⟩

def w305471 (z : V) (T : Finset ι) (θ : ℝ) : v995607 dep V :=
  ⟨z, fun β => if w036615.v153197 β ∈ T then 1 else 0, 0, o097893 dep T * s.A - θ * s.N⟩

def w142726 (β : w036615 dep) : w689164 (v995607 dep V) := .atom (w907786 dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩

def M : w689164 (v995607 dep V) :=
  match (Finset.univ : Finset (w036615 dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .v978533 (w142726 dep s β) (l.map (w142726 dep s))

def v129527 : w689164 (v995607 dep V) :=
  M dep s ⊓ .v350108 (.atom (v036057 dep s 1 1)) ((Finset.univ : Finset (w036615 dep)).toList.map fun β =>
    .atom (w907786 dep β (s.A + s.ε * s.N)))

def S : w667447 ι V → w689164 (v995607 dep V)
  | .t z T θ => (M dep s ⊓ .atom (w305471 dep s z T θ)) ⊔ v129527 dep s
  | .c ω γ => (M dep s ⊓ .atom (v036057 dep s ω γ)) ⊔ v129527 dep s

end w816080

end w257812

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : w080701.w630197 p} {n : ℕ}

def w634623 (s : w816080) (ζ : w075803.w745122 W n) (E : w536022 dep → w080701.w131897 → ZMod (p ^ n)) (σ : ℝ)
    {V : Type} (y : V → ι → ℤ) (x : w689164 (w667447 ι V)) : W.M.Sub Unit :=
  (x.v011456 fun a => w816080.S dep s (w984794 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
    (w616971 ζ E σ)

end Mod

end w439130.G
