module
public import P.M69642
public import P.M69302
public import P.M43883
public import P.M28661
public import P.M84161
public import P.M89781
public import P.M89851
public import P.M08891

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

def w356041 : Prop :=
  (∀ p : ℕ, w357961.w560388.v383305 p = Set.Ioo 1 (p : ℝ)) ∧
    ∀ (p : ℕ) (η l : ℝ), w357961.w080701.w478944 p η l ↔
      7 ≤ p ∧ 0 < η ∧ η < 1 / 4 ∧ 1 ≤ w357961.w080701.lo η l ∧ w357961.w080701.v579514 η l ≤ p

def w062931 (A : v746865) : Prop :=
  ∀ (P : Nat.Primes) (y z : A.M.F), (Set.range z.step).Finite → (∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) →
    (A.pl P).b y ((A.pl P).v885041 z) ≤ w530770 (A.w420401 P y).w219048 (A.w420401 P z).w219048

def w230002 (A : v746865) : Prop :=
  ∀ (ℓ : Nat.Primes), ∀ U ∈ A.v160903, ∀ U' ∈ A.v160903, A.w199037 ℓ (U ⊔ U') = A.w199037 ℓ U ⊔ A.w199037 ℓ U'

def v036057 (p : ℕ) (γ : ℝ → ℝ≥0) : ℝ → ℝ≥0 := (w357961.w560388.v383305 p).indicator γ

def w849085 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : Prop :=
  (∀ m, Measurable (a m)) ∧ (∃ B : ℝ≥0, ∀ m μ, a m μ ≤ B) ∧ (∀ m μ, a (m + 1) μ ≤ a m μ) ∧
    ∀ m, n ≤ m → a m = 0

def v108763 (j : ℕ) (I : Set ℝ) : ℕ → ℝ → ℝ≥0 := fun m => if m < j then I.indicator 1 else 0

def w255659 {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} (S : w357961.w560388.w911996 D) (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (E : w131897 → ZMod (p ^ n)) : W.M.F :=
  w381257 (Finset.range n) fun m => S.G (v036057 p (a m - a (m + 1))) n (m + 1) E

def v068534 (Q : ℕ) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := ∑' i : ℤ, γ (μ * (Q : ℝ) ^ i)

def w239044 {m : ℕ} [NeZero m] (τ : ℝ) (E : w131897 → ZMod m) (V : w131897 → ℤ) : Prop :=
  w369767 E ∧ v780494 (fun ω => E ω ≠ w398963 m V ω) ≤ τ

def w791921 (x : ℝ) : Finset Nat.Primes := (Finset.range (⌊x⌋₊ + 1)).subtype Nat.Prime

def w139362 (x y : ℝ) : Finset Nat.Primes := (w791921 y).filter fun P => x ≤ (P : ℝ)

open Classical in
def w992336 (x y ε : ℝ) (Q : Nat.Primes → Prop) : Prop :=
  ∑ P ∈ (w139362 x y).filter (fun P => ¬ Q P), Real.log P ≤ ε * ∑ P ∈ w139362 x y, Real.log P

def w710744 (γ : ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun m => if m = 0 then γ else 0

structure v052466 where
  S : Finset Nat.Primes
  w : Nat.Primes → ℝ
  Λ : ℝ
  w077387 : 0 < Λ
  w899016 : ∀ P ∈ S, 7 ≤ (P : ℕ)
  nonneg : ∀ P, 0 ≤ w P
  supp : ∀ P ∉ S, w P = 0
  w654244 : ∑ P ∈ S, w P = 1
  w719171 : ∀ P ∈ S, w P ≤ Real.log P / Λ

namespace v052466

def v804745 (ω : v052466) (lo hi : ℝ) : Prop := ∀ P ∈ ω.S, lo ≤ (P : ℝ) ∧ (P : ℝ) ≤ hi

def v820467 (ω : v052466) (Y : ℕ) (ζ : ℝ) : Prop := ∀ P ∈ ω.S, Y < (P : ℕ) ∧ (P : ℝ) ≤ Y * (1 + ζ)

open Classical in
def w953472 (ω : v052466) (ε : ℝ) (Q : Nat.Primes → Prop) : Prop := ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ ε

end v052466

structure w178017 where
  A : v746865
  d : v622112 A
  w727006 : d.w339979 2000
  exact : w230002 A
  w012600 : w356041
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, v873289 (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → w357961.w560388.w911996 (digits P)

namespace w178017
variable (w : w178017)

def v439092 (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : w131897 → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  if h : 7 ≤ (P : ℕ) then (w.core P).v133105 (w255659 (w.sys P h) n a E) else 0

def w173384 (P : Nat.Primes) (γ : ℝ → ℝ≥0) (e : w131897 → ZMod (P : ℕ)) : (w.A.res P).M.F :=
  (w.core P).v133105 ((w.digits P).w173384 (v036057 P γ) e)

def v090508 (x : w.A.M.F) (R B e : ℝ) : Prop := ∃ y, IsRat w.d y R B ∧ dist y x ≤ e

def w851305 (ω : v052466) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) {q : ℕ} (X : w131897 → ZMod q) (x : w.A.M.F) (e τ ε : ℝ) :
    Prop :=
  ω.w953472 ε fun P => ∀ E : w131897 → ZMod ((P : ℕ) ^ n), w239044 τ E (w136914 X) → dist (w.A.w420401 P x) (w.v439092 P n a E) ≤ e

structure w223076 (ω : v052466) (q : ℕ) [NeZero q] (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (w131897 → ZMod q) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, w369767 X → (Y X).v463997 = 0
  fix : ∀ X, w369767 X → v050344 X (Y X)
  approx : ∀ X, w369767 X → w.v090508 (Y X) R B e
  names : ∀ X, w369767 X → w.w851305 ω n a X (Y X) e τ ε

end w178017

end w883580
