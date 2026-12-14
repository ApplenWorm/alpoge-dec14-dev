module
public import P.M48059
public import P.M81457
public import P.M64399

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w560388
open _root_.w357961
open w903466 v767560 w080701

section Modules
variable {p m : ℕ}

abbrev w943200 (p m : ℕ) : Type := Submodule (ZMod (p ^ (m + 1))) (w617383 p m)

def w415338 (N : w943200 p m) : Prop := ∀ᶠ l in atTop, v663444 l ∈ N

def w480725 (N : w943200 p m) : Prop := N.FG ∨ w415338 N

def w339841 (A B : w943200 p m) : ℝ := Real.logb p (B.toAddSubgroup.relIndex A.toAddSubgroup)

def v481252 (g : w234091 p m) (N : w943200 p m) : w943200 p m := N.map g.1.toLinearMap

def v642264 (a : w617383 p m) (j : ℕ) : w943200 p m := Submodule.span _ {(p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a}

def v930599 (g : w234091 p m) {d : ℕ} (j : Fin d → ℕ) : w943200 p m := ⨆ l : Fin d, v642264 (w080701.v099498 g l) (j l)

def w278090 (g : w234091 p m) (d : ℕ) : w943200 p m := Submodule.span _ (w080701.v099498 g '' Set.Ici d)

def hyp (g : w234091 p m) (l : ℕ) : w943200 p m := Submodule.span _ (w080701.v099498 g '' {l}ᶜ)

def v265048 (g : w234091 p m) (N : w943200 p m) : Prop :=
  ∃ (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ (N = v930599 g j ∨ N = v930599 g j ⊔ w278090 g d)

def w858603 (g : w234091 p m) (l : ℕ) (N : w943200 p m) : Prop := (N.FG ∧ N ≤ hyp g l) ∨ (w415338 N ∧ w080701.v099498 g l ∈ N)

def w788448 (g : w234091 p m) (s : ZMod (p ^ (m + 1))) : w943200 p m :=
  Submodule.span _ {w080701.v099498 g 0 + s • w080701.v099498 g 1, (p : ZMod (p ^ (m + 1))) • w080701.v099498 g 1}

end Modules

inductive Cone {L : Type} [w694147 L] (gen : Set (w560912 L)) : w560912 L → Prop
  | gen {y} : y ∈ gen → Cone gen y
  | zero : Cone gen 0
  | box {y y'} : Cone gen y → Cone gen y' → Cone gen (y ⊞₂ y')
  | smul {y} (c : ℝ≥0) : Cone gen y → Cone gen (c • y)

def v645707 {L : Type} [w694147 L] (y : w560912 L) : Prop := y.v008408 = gaussianReal 0 (w225675 y ^ 2).toNNReal

variable {p : ℕ} [Fact p.Prime]

open Classical in
def w741632 {M : w322504.{0} (w702044 p)} (a b c : M.F) (v : OnePoint (w702044 p)) : M.F :=
  if v = ((0 : w702044 p) : OnePoint (w702044 p)) then a else if v = ((1 : w702044 p) : OnePoint (w702044 p)) then b else c

open Classical in
def w592841 (p : ℕ) [Fact p.Prime] : Finset (OnePoint (w702044 p)) :=
  {((0 : w702044 p) : OnePoint (w702044 p)), ((1 : w702044 p) : OnePoint (w702044 p)), OnePoint.infty}

structure w199202 (m : ℕ) {M : w322504.{0} (w702044 p)} (κ : ℝ) (ζ : w943200 p m → M.F) : Prop where
  mass : M.v296260 = 1
  pos : 0 < κ
  bot : ζ ⊥ = 0
  top : ζ ⊤ = 0
  mod : ∀ N N', w480725 N → w480725 N' → ζ N ⊞₂ ζ N' = ζ (N ⊔ N') ⊞₂ ζ (N ⊓ N')
  w361286 : ∀ N N' : w943200 p m, N.FG → N'.FG → w530770 (ζ N) (ζ N') = κ * w339841 (N ⊓ N') ⊥
  w107468 : ∀ N C : w943200 p m, N.FG → w415338 C → w530770 (ζ N) (ζ C) = -(κ * w339841 N C)
  w871252 : ∀ C C' : w943200 p m, w415338 C → w415338 C' → w530770 (ζ C) (ζ C') = κ * w339841 ⊤ (C ⊔ C')

structure w760996 (m : ℕ) {M : w322504.{0} (w702044 p)} (κ : ℝ) (ζ : w943200 p m → M.F) : Prop extends w199202 m κ ζ where
  flat : ∀ g, w062227 {y | Cone (ζ '' {N | v265048 g N}) y}
  normal : ∀ g y, Cone (ζ '' {N | v265048 g N}) y → v645707 y
  base : ∀ g, v090231 p (w592841 p) (w741632 (ζ (.span _ {w080701.v099498 g 0})) (ζ (w788448 g 1)) (ζ (.span _ {w080701.v099498 g 1}))) =
    v090231 p (w592841 p) (w741632 (ζ (w788448 g 0)) (ζ (.span _ {w080701.v099498 g 0 + w080701.v099498 g 1})) (ζ (.span _ {w080701.v099498 g 1})))
  w445052 : ∀ g (s : ZMod p),
    w926984 p (w592841 p) (w741632 (ζ (.span _ {w080701.v099498 g 0})) (ζ (w788448 g 1)) (ζ (.span _ {w080701.v099498 g 1}))) (v343061 p s) =
      ζ (.span _ {w080701.v099498 g 0, w080701.v099498 g 1}) ⊞₂ ζ (w788448 g s.val)

structure w248723 (m : ℕ) (Ω : w322504.{0} (w702044 p)) (κ : ℝ) where
  act : w322504.w696799 (w234091 p m) Ω
  ζ : w943200 p m → Ω.F
  w727006 : w760996 m κ ζ
  w163620 : ∀ g N, w480725 N → act.w392085 g (ζ N) = ζ (v481252 g N)
  w517237 : ∀ g l j, j ≤ m + 1 → ∃ (M : w322504.{0} (w702044 p)) (φ : Ω.tov747052.Hom M.tov747052) (h : w322504.w289513 φ) (o : M.F),
    w560912.w880964 (w322504.w842033 φ (h Unit) (ζ (v642264 (w080701.v099498 g l) j))) o ∧
    ∀ N, (∃ j' ≤ j, N = v642264 (w080701.v099498 g l) j') ∨ w858603 g l N →
      w560912.w746031 (w322504.w842033 φ (h Unit) (ζ (v642264 (w080701.v099498 g l) j))) o (w322504.w842033 φ (h Unit) (ζ N))

variable [NeZero p] {W : w630197 p} {n : ℕ}

structure v741353 (ζ : w075803.w745122 W n) (κ : ℝ) {σ : Type} (j : σ → ℕ) (E : σ × Bool → w131897 → ZMod (p ^ n)) where
  Ω : σ → w322504.{0} (w702044 p)
  X : ∀ β, w248723 (j β) (Ω β) κ
  φ : ∀ β, (Ω β).tov747052.Hom W.M.tov747052
  w553964 : ∀ β, w322504.w289513 (φ β)
  w775305 : ∀ β β' N N', β ≠ β' → w480725 N → w480725 N' →
    w530770 (w322504.w842033 (φ β) (w553964 β Unit) ((X β).ζ N)) (w322504.w842033 (φ β') (w553964 β' Unit) ((X β').ζ N')) = 0
  w166783 : ∀ β (y : ZMod (p ^ n)) (i : Fin n), (i : ℕ) ≤ j β →
    w322504.w842033 (φ β) (w553964 β Unit) ((X β).ζ (v642264 (v663444 0 + v040221 p (j β + 1) y • v663444 1) (i + 1))) =
      ζ (fun _ : Unit => E (β, false) + y • E (β, true)) (Pi.single ((), i) 1)
  w919275 : ∀ β (i : Fin n), (i : ℕ) ≤ j β →
    w322504.w842033 (φ β) (w553964 β Unit) ((X β).ζ (v642264 (v663444 1) (i + 1))) = ζ (fun _ : Unit => E (β, true)) (Pi.single ((), i) 1)

structure v307400 (ζ : w075803.w745122 W n) (κ : ℝ) : Prop where
  pos : 0 < κ
  zeta : ∃ κ₁ l, w075803.w216828 ζ κ κ₁ l
  normal : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a,
    w369767 (fun ω α => E α ω) → v645707 (ζ E a)
  blocks : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ) (E : σ × Bool → w131897 → ZMod (p ^ n)),
    (∀ β, j β < n) → w369767 (fun ω α => E α ω) → Nonempty (v741353 ζ κ j E)

end w357961.w534253.w357961.w560388
