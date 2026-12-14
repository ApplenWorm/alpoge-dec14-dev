module

public import P.M30952
public import P.M08541
public import P.M50908

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (Box w648824 w838105 Sc w136914 v156606)
export _root_.w357961.w080701 (v224196 up)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.Box
export _root_.w357961.w080701.Box (X Y)
end w357961.w534253.w357961.w080701.Box
namespace w357961.w534253.w357961.w080701.Sc
export _root_.w357961.w080701.Sc (lam)
end w357961.w534253.w357961.w080701.Sc
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466

namespace Sc
open _root_.w357961.w080701.Sc
def v115716 (s : Sc) (n C₀ k : ℕ) : ℕ := s.v929462 n C₀ ^ k + 2
instance (s : Sc) (n C₀ k : ℕ) : NeZero (s.v115716 n C₀ k) := ⟨Nat.succ_ne_zero _⟩
theorem w361384 (s : Sc) (n C₀ k : ℕ) : 2 ≤ s.v115716 n C₀ k := le_add_self
def w900349 (s : Sc) : ℝ≥0 := s.lam.toNNReal
def w687699 (s : Sc) (r : ℕ) : ℝ≥0 := (s.t ^ r).toNNReal
def w456816 (s : Sc) (c : ℕ) : ℝ≥0 := (s.w109547 c).toNNReal
def w253057 (s : Sc) (C₀ : ℕ) : ℕ := ⌊s.J ^ (3 * C₀)⌋₊
end Sc
def ex (n j : ℕ) : ℕ := 50 + 2 * (n - j)
def w748927 (K : Type) [Field K] {m : ℕ} (i : Fin (m + 1)) : K := (((i : ℕ) + 1 : ℕ) : K)
def Box.w864864 {q q' : ℕ} (B : Box q q') : w131897 → ZMod q := w205776 (B.g 6) B.X

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {lam η : ℝ} (T : v298554 W n lam η)
variable {q : ℕ} [NeZero q]

structure w681938 (j : ℕ) (δ : ℝ) (yo : (w131897 → ZMod q) → W.M.F) : Prop where
  eqv : Eqv yo
  w807418 : ∀ X, w369767 X → w074979 δ (T.q j) X (fun x => (x.val : ZMod (p ^ n))) (yo X)
  up : w838105 δ yo fun X => w999028 η lam • w851296 W X
def w949109 (s : Sc) (j : ℕ) (δ : ℝ) (q' : ℕ) [NeZero q'] (yo : (w131897 → ZMod q) → W.M.F) : Prop :=
  ∀ (X : w131897 → ZMod q) (Y : w131897 → ZMod q') (E : w131897 → ZMod (p ^ n)), w369767 (v908891 X Y) →
    w648824 s E (w136914 Y) →
    dist (yo (v156606 X fun ω => p * w136914 Y ω) ⊞₂ w999028 η lam • T.G j E) (yo X ⊞₂ w999028 η lam • T.G j E) ≤ δ
structure w286200 (j : ℕ) (δ m : ℝ) (yo : (w131897 → ZMod q) → W.M.F) : Prop where
  one : ∀ (X : w131897 → ZMod q) (V : w131897 → ℤ), w369767 X → Indep X V →
    (∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) →
    dist (yo (v156606 X V)) (yo X) ≤ δ
  two : ∀ (X : w131897 → ZMod q) (E : w131897 → ZMod (p ^ n)), w369767 (v908891 X E) →
    dist (yo (v156606 X fun ω => -(p * w136914 E ω)) ⊞₂ w999028 η lam • T.G j E) (yo X ⊞₂ w999028 η lam • T.G j E) ≤ δ
structure w698470 (j : ℕ) (δ : ℝ) (yh : (w131897 → ZMod (p ^ n)) → W.M.F) : Prop where
  eqv : Eqv yh
  up : w838105 δ yh fun E => lam.toNNReal • w851296 W E
  low : w838105 δ (fun E => lam.toNNReal • T.G (j + 1) E) yh
  high : w838105 δ yh fun E => lam.toNNReal • T.f j E
def w430135 {q q' : ℕ} (θ : ℝ≥0) (B : Box q q') (z : W.M.F) : W.M.F :=
  v036057 W θ (w512847 p (fun v => (w074350 v : ℤ)) (fun v => B.g (w074350 v) • z) 6)

variable {T}
theorem w681938.mono {j δ δ'} {yo : (w131897 → ZMod q) → W.M.F} (h : w681938 T j δ yo) (hδ : δ ≤ δ') :
    w681938 T j δ' yo :=
  ⟨h.eqv, fun X hX E hE hI => (h.w807418 X hX E hE hI).trans hδ,
    fun E E' hE => (h.up E E' hE).trans hδ⟩
theorem w949109.mono {s j δ δ' q'} [NeZero q'] {yo : (w131897 → ZMod q) → W.M.F} (h : w949109 T s j δ q' yo)
    (hδ : δ ≤ δ') : w949109 T s j δ' q' yo :=
  fun X Y E hU hH => (h X Y E hU hH).trans hδ
theorem w286200.mono {j δ δ' m} {yo : (w131897 → ZMod q) → W.M.F} (h : w286200 T j δ m yo)
    (hδ : δ ≤ δ') : w286200 T j δ' m yo :=
  ⟨fun X V hX hI hV => (h.one X V hX hI hV).trans hδ, fun X E hU => (h.two X E hU).trans hδ⟩
theorem w698470.mono {j δ δ'} {yh : (w131897 → ZMod (p ^ n)) → W.M.F} (h : w698470 T j δ yh) (hδ : δ ≤ δ') :
    w698470 T j δ' yh :=
  ⟨h.eqv, fun E E' hE => (h.up E E' hE).trans hδ, fun E E' hE => (h.low E E' hE).trans hδ,
    fun E E' hE => (h.high E E' hE).trans hδ⟩
end w357961.w534253.w357961.w080701
