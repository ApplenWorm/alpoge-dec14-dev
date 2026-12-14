import P.M89267
import P.M01207

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure v088177 (K : v479324 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  w559634 : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (w036615 dep) ≤ K.Q

def w544844 {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section w109213
variable (K : v479324 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev w001217 : Type := w036615 dep × Fin (K.Q ^ 13 + 1)
abbrev w529675 : Type := w001217 K dep ⊕ w536022 dep
def v153280 (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def w473205 (β : w036615 dep) : ℕ → w529675 K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
def v115716 : w529675 K dep → ℝ
  | .inl x => K.w085161 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.w085161
  | .inr (_, true) => K.w922789
def w959806 (x : w001217 K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ v153280 K τ (G.w036615.v153197 x.1.1) then w544844 (G.w036615.v879376 x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
def v604374 : w529675 K dep × Fin n → ℝ≥0
  | (.inl x, j) => w959806 K dep τ (x, j)
  | (.inr _, _) => 0
def w656684 : w529675 K dep × Fin n → ℝ≥0
  | (.inl x, j) => w959806 K dep τ (x, j)
  | (.inr (β, false), j) => w544844 (G.w036615.v879376 β) 0 j
  | (.inr (_, true), _) => 0
def v929462 : w536022 dep → w529675 K dep
  | (β, false) => w473205 K dep β (v153280 K τ (G.w036615.v153197 β))
  | (β, true) => .inr (β, true)
def w456816 (ω : ι → ℝ≥0) : w536022 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β) then w544844 (G.w036615.v879376 β) (v153280 K τ (G.w036615.v153197 β)) j else 0
  | ((_, false), _) => 0
def w767357 (ω : ι → ℝ≥0) : w529675 K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => w456816 K dep τ ω (x, j)
def w318681 (u : ℤ) (v : w529675 K dep → ℤ) : w529675 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ v153280 K τ (G.w036615.v153197 x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (w473205 K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)
def w642389 (z : ι → ℤ) : (w529675 K dep → ℤ) → w529675 K dep → ℤ :=
  w628006 (fun β : w036615 dep => v929462 K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.w036615.v153197 β)
def w950052 (y : ι → ℤ) : (w529675 K dep → ℤ) → w529675 K dep → ℤ :=
  w628006 (fun β : w036615 dep => (Sum.inr (β, false) : w529675 K dep)) (fun β => .inr (β, true)) fun β => y (G.w036615.v153197 β)

structure v162585 where
  I : Finset v642603
  I' : Finset v642603
  Z : w529675 K dep → v936915
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  w821279 : Disjoint I I'
  w279447 : ∀ x, DependsOn (Z (.inl x)) (I : Set v642603)
  w993046 : ∀ x, DependsOn (Z (.inr x)) (I' : Set v642603)
  w024166 : w931289 Z (v115716 K dep) 0
  w495615 : w931289 (Z ∘ v929462 K dep τ) (v115716 K dep ∘ v929462 K dep τ) 0
  w370594 : K.w765278 (Z ∘ Sum.inl) (w959806 K dep τ) y₀ (K.w485201 60) 100 1
  w595336 : K.w765278 Z (v604374 K dep τ) y₀ (K.w485201 60) 100 1
  w377796 : K.w493815 yp ∧ K.w765278 Z (w656684 K dep τ) yp (K.w485201 60) 100 1
  w000284 : ∀ ω, K.w765278 (Z ∘ v929462 K dep τ) (w456816 K dep τ ω) (Θ ω) (K.w485201 60) 100 1
  w801304 : ∀ ω, K.w765278 Z (w767357 K dep τ ω) (Θ ω) (K.w485201 60) 100 1
variable {K dep τ}
def v162585.F (R : v162585 K dep τ) : w536022 dep → v936915 := R.Z ∘ v929462 K dep τ
def v162585.v749107 (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.pl q).v885041 ((m : ℝ≥0) • R.y₀)
def v162585.w752587 (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.pl q).v885041 ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure w767388 (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.S.W
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.w922789
  step : ∀ (β : w036615 dep) (i : ℕ), i + 1 ≤ v153280 K τ (G.w036615.v153197 β) → w737117 (A := A) (q := q) R.Z ((A.pl q).v885041 ((m : ℝ≥0) • R.yp))
    (fun v => Function.update v (w473205 K dep β (i + 1)) (v (w473205 K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (w473205 K dep β i)))
    (K.π / (K.Q : ℝ) ^ 20) (m * K.w485201 59)
def v162585.v599355 (R : v162585 K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.v345744 q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def v162585.w348885 (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  w737117 R.Z (R.v749107 q m) (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end w109213

section Laws
variable (K : v479324 d n) {dep : ι → ℕ} (q : Nat.Primes) (w892880 : ι → ℕ) (Λ : A.X q) (F : w536022 dep → v936915)
def w878527 (z : ι → ℤ) : Prop := ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ w892880 l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
def w885145 (z : ι → ℤ) : Prop := ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l => y l * ((q : ℕ) : ℤ) ^ w892880 l
def w108645 : Prop := Real.log (q : ℕ) * dist Λ v887503.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def w761396 : Prop := ∀ (y : A.M.F) (e : ℝ), K.w698470 y → 0 ≤ e → v234420.w836350 K.S F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -w781854 d q Λ y ≤ K.w485201 10 * K.J * w225675 y.w219048 + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.w485201 40 * K.J
def w224007 (w975828 : w536022 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : w036615 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.w765278 F ((N : ℝ≥0) • G.wt dep s t) y (N * K.w485201 50) 10 (K.Q ^ 10) →
  N * (K.v818239 w975828 (G.wt dep s t) - K.w485201 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.pl q).b y Λ
def w503892 : Prop := ∀ z, w885145 K q w892880 z →
  ∃ h : w354531, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.w485201 10 * K.J ∧ w932892 (w060389 h F) (G.v099498 dep z F) K.π
def w257245 (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.w765278 F (G.wt dep 0 fun β => ω (G.w036615.v153197 β)) x (K.w485201 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (w225675 x.w219048 + K.w485201 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * w530770 v.w219048 x.w219048 - K.w485201 10 * K.J * w225675 v.w219048 ≤ Real.log (q : ℕ) * (A.pl q).b v p
end Laws

structure v235887 (K : v479324 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : w536022 dep → v936915
  w975828 : w536022 dep → ℝ
  w892880 : ι → ℕ
  mv : (ι → ℤ) → w354531
  mem : q ∈ K.S.W
  w907786 : (A.pl q).w907786 Λ = 0
  w024166 : w931289 F w975828 0
  size : ∀ α, w975828 α ∈ K.S.sizes ∧ K.w922789 ≤ w975828 α
  w938749 : ∀ β, w975828 (β, true) + K.w922789 ≤ w975828 (β, false)
  w382937 : ∀ l, τ l * K.J ≤ w892880 l * Real.log (q : ℕ) ∧ w892880 l * Real.log (q : ℕ) ≤ 2 * K.J
  w396783 : mv 0 = 1
  w616100 : ∀ z, w878527 K q w892880 z → w932892 (w060389 (mv z) F) (G.v099498 dep z F) K.π
  w994276 : w108645 K q Λ
  top : w761396 K q Λ F
  w464261 : w224007 K q Λ F w975828
  small : w503892 K q w892880 Λ F

def w565990 {dep : ι → ℕ} {N : ℕ} (q : ℕ) (w892880 : ι → ℕ) (z : ι → ℤ) (E : w536022 dep → w131897 → ZMod N) : w536022 dep → w131897 → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.w036615.v153197 β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ w892880 (G.w036615.v153197 β) * E (β, true) ω
abbrev w077784 (A : v746865) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → w131897 → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit
def w660530 {dep : ι → ℕ} (s t : w036615 dep → ℝ≥0) : Prop := (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace v235887
variable {K : v479324 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : v235887 K dep τ)
abbrev w668408 (z : ι → ℤ) : Prop := w878527 K a.q a.w892880 z
def w769482 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.pl a.q).w907786 p = 0 ∧ w257245 K a.q a.Λ a.F ω p ∧
  ∀ z, a.w668408 z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.w485201 10 * K.J
def v364617 (x : G.v995607 dep (ι → ℤ)) : Prop := a.w668408 x.y ∧ w660530 x.s x.t
def v494687 (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := w389865 d a.q (a.mv z • a.Λ) T
def w411932 (z : ι → ℤ) (s t : w036615 dep → ℝ≥0) (b : ℝ) : w077784 A n (w536022 dep) :=
  fun P E => (K.S.ζ' P (w565990 a.q a.w892880 z E) (G.wt dep s t)).step b
def w059462 (T : A.M.Sub Unit) (U : w077784 A n (w536022 dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.v968609 T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.S.w953472 (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, w395727 ((P : ℕ) ^ n) a.F E (90 * K.π) → w919496.v560712 (A.red P T) (U P E) ≤ ϱ
def w021609 (U : w077784 A n (w536022 dep)) : Prop := ∀ P ∈ K.S.W, P ≠ a.q → ∀ E, w369767 (fun ω α => E α ω) →
  ∀ h : w354531, (∀ α, w205776 h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E
structure w516549 where
  x : (w036615 dep → ℝ≥0) → (w036615 dep → ℝ≥0) → A.M.F
  w499190 : (w036615 dep → ℝ≥0) → (w036615 dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.w152852 (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.w493815 (x s t) ∧ K.w765278 a.F (G.wt dep s t) (x s t) (K.w485201 60) 100 1 ∧
    d.D (x s t) ≤ K.v818239 a.w975828 (G.wt dep s t) + K.w485201 60 * K.lam * K.J ∧ w225675 (x s t).w219048 ≤ K.Q * K.lam ∧
    w781854 d a.q a.Λ (x s t) ≤ 2 * K.w485201 9 * K.lam * K.J
  w247121 : ∀ s t b, b * K.sig ≤ w499190 s t b ∧ w499190 s t b ≤ b * K.sig + 2 * K.w485201 4
  w983705 : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.w485201 4 * K.J) ≤ w389865 d a.q a.Λ ((x s t).step (w499190 s t b))
variable {a}
def w516549.val (V : a.w516549) (x : G.v995607 dep (ι → ℤ)) : A.M.Sub Unit :=
  w362792 A (a.mv x.y) ((V.x x.s x.t).step (V.w499190 x.s x.t x.β))
def w516549.w253013 (V : a.w516549) (x : G.v995607 dep (ι → ℤ)) : w077784 A n (w536022 dep) := a.w411932 x.y x.s x.t (V.w499190 x.s x.t x.β)
end v235887

end w439130.E.w816080
