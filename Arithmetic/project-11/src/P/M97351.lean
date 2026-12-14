import P.M14276
import P.M01207
import P.M12104
import P.M38825

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure w554842 (K : w444176 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  w036579 : ∀ l, 0 < dep l ∧ dep l ≤ n
  w814941 : ∀ l, τ l ≤ 1
  w345748 : Fintype.card (w036615 dep) ≤ K.Q

def w646265 {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 :=
  if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section w109213
variable (K : w444176 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

abbrev w480783 : Type := w036615 dep × Fin (K.Q ^ 13 + 1)

abbrev w028244 : Type := w480783 K dep ⊕ w536022 dep

def w183528 (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1

def w473205 (β : w036615 dep) : ℕ → w028244 K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)

def w719274 : w028244 K dep → ℝ
  | .inl x => K.w070873 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.w861225
  | .inr (_, false) => K.w070873
  | .inr (_, true) => K.w544112

def w575901 (x : w480783 K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 x.1.1) then
    w646265 (G.w036615.v879376 x.1.1) ((x.1.2 : ℕ) + 1) x.2
  else 0

def w507064 : w028244 K dep × Fin n → ℝ≥0
  | (.inl x, j) => w575901 K dep τ (x, j)
  | (.inr _, _) => 0

def w717301 : w028244 K dep × Fin n → ℝ≥0
  | (.inl x, j) => w575901 K dep τ (x, j)
  | (.inr (β, false), j) => w646265 (G.w036615.v879376 β) 0 j
  | (.inr (_, true), _) => 0

def w766202 : w536022 dep → w028244 K dep
  | (β, false) => w473205 K dep β (w183528 K τ (G.w036615.v153197 β))
  | (β, true) => .inr (β, true)

def w520435 (ω : ι → ℝ≥0) : w536022 dep × Fin n → ℝ≥0
  | ((β, true), j) =>
    if ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β) then w646265 (G.w036615.v879376 β) (w183528 K τ (G.w036615.v153197 β)) j
    else 0
  | ((_, false), _) => 0

def w745136 (ω : ι → ℝ≥0) : w028244 K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => w520435 K dep τ ω (x, j)

def w078492 (u : ℤ) (v : w028244 K dep → ℤ) : w028244 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (w473205 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

def w521337 (z : ι → ℤ) : (w028244 K dep → ℤ) → w028244 K dep → ℤ :=
  w582202 (fun β : w036615 dep => w766202 K dep τ (β, false)) (fun β => .inr (β, true))
    fun β => z (G.w036615.v153197 β)

def w716716 (y : ι → ℤ) : (w028244 K dep → ℤ) → w028244 K dep → ℤ :=
  w582202 (fun β : w036615 dep => (Sum.inr (β, false) : w028244 K dep)) (fun β => .inr (β, true))
    fun β => y (G.w036615.v153197 β)

structure w348423 where
  I : Finset v642603
  I' : Finset v642603
  Z : w028244 K dep → w226370
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  w821279 : Disjoint I I'
  w279447 : ∀ x, DependsOn (Z (.inl x)) (I : Set v642603)
  w993046 : ∀ x, DependsOn (Z (.inr x)) (I' : Set v642603)
  w024166 : w265253 Z (w719274 K dep) 0
  w495615 : w265253 (Z ∘ w766202 K dep τ) (w719274 K dep ∘ w766202 K dep τ) 0
  w370594 : K.w876224 (Z ∘ Sum.inl) (w575901 K dep τ) y₀ (K.w717789 60) 100 1
  w595336 : K.w876224 Z (w507064 K dep τ) y₀ (K.w717789 60) 100 1
  w377796 : K.w077889 yp ∧ K.w876224 Z (w717301 K dep τ) yp (K.w717789 60) 100 1
  w000284 : ∀ ω, K.w876224 (Z ∘ w766202 K dep τ) (w520435 K dep τ ω) (Θ ω) (K.w717789 60) 100 1
  w801304 : ∀ ω, K.w876224 Z (w745136 K dep τ ω) (Θ ω) (K.w717789 60) 100 1

variable {K dep τ}

def w348423.v761929 (R : w348423 K dep τ) : w536022 dep → w226370 := R.Z ∘ w766202 K dep τ

def w348423.v922057 (R : w348423 K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q :=
  (A.pl q).v885041 ((m : ℝ≥0) • R.y₀)

def w348423.w368079 (R : w348423 K dep τ) (q : Nat.Primes) (m : ℕ)
    (ω : ι → ℝ≥0) : A.X q :=
  (A.pl q).v885041 ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))

structure w319818 (R : w348423 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.level.w473136
  pos : 0 < m
  lo : K.w861225 - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.w861225 - K.w544112
  step : ∀ (β : w036615 dep) (i : ℕ), i + 1 ≤ w183528 K τ (G.w036615.v153197 β) →
    w110946 (A := A) (q := q) R.Z ((A.pl q).v885041 ((m : ℝ≥0) • R.yp))
      (fun v => Function.update v (w473205 K dep β (i + 1))
        (v (w473205 K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (w473205 K dep β i)))
      (K.π / (K.Q : ℝ) ^ 20) (m * K.w717789 59)

def w348423.w489553 (R : w348423 K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.v345744 q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η

def w348423.w460297 (R : w348423 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  w110946 R.Z (R.v922057 q m) (w078492 K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4)
    (m * (2 * (K.Q : ℝ) ^ 2 * K.w014017))

end w109213

section Laws
variable (K : w444176 d n) {dep : ι → ℕ} (q : Nat.Primes) (w892880 : ι → ℕ) (Λ : A.X q)
  (F : w536022 dep → w226370)

def w989505 (z : ι → ℤ) : Prop :=
  ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ w892880 l * Real.exp (K.J / (K.Q : ℝ) ^ 12)

def w874569 (z : ι → ℤ) : Prop :=
  ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
    z = fun l => y l * ((q : ℕ) : ℤ) ^ w892880 l

def w766658 : Prop := Real.log (q : ℕ) * dist Λ v887503.o ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J

def w380486 : Prop :=
  ∀ (y : A.M.F) (e : ℝ), K.w410513 y → 0 ≤ e →
    v288354.w836350 K.level F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
    -w620020.w680012 d q Λ y ≤ K.w717789 10 * K.J * w225675 y.w219048 + (K.Q : ℝ) ^ 11 *
        K.w014017 * K.J * e +
      K.w717789 40 * K.J

def w224007 (w975828 : w536022 dep → ℝ) : Prop :=
  ∀ (N : ℕ) (s t : w036615 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    K.w876224 F ((N : ℝ≥0) • G.wt dep s t) y (N * K.w717789 50) 10 (K.Q ^ 10) →
    N * (K.w557612 w975828 (G.wt dep s t) - K.w717789 9 * K.w014017 * K.J) ≤
      Real.log (q : ℕ) * (A.pl q).b y Λ

def w634958 : Prop :=
  ∀ z, w874569 K q w892880 z → ∃ h : w354531,
    Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.w717789 10 * K.J ∧ w587580 (w982874 h F) (G.v099498 dep z
        F) K.π

def w241653 (ω : ι → ℝ≥0) (p : A.X q) : Prop :=
  ∀ x : A.M.F, K.w876224 F (G.wt dep 0 fun β => ω (G.w036615.v153197 β)) x (K.w717789 50) 10 (K.Q ^ 10) →
    Real.log (q : ℕ) * dist p Λ ≤ K.J * (w225675 x.w219048 + K.w717789 10) ∧ ∀ v : A.M.F,
      Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * w530770 v.w219048 x.w219048 - K.w717789 10 * K.J * w225675 v.w219048 ≤
        Real.log (q : ℕ) * (A.pl q).b v p

end Laws

structure v235887 (K : w444176 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  frame : w536022 dep → w226370
  w683768 : w536022 dep → ℝ
  w734448 : ι → ℕ
  move : (ι → ℤ) → w354531
  mem : q ∈ K.level.w473136
  w907786 : (A.pl q).w907786 Λ = 0
  w024166 : w265253 frame w683768 0
  size : ∀ α, w683768 α ∈ K.level.sizes ∧ K.w544112 ≤ w683768 α
  w938749 : ∀ β, w683768 (β, true) + K.w544112 ≤ w683768 (β, false)
  w592179 : ∀ l, τ l * K.J ≤ w734448 l * Real.log (q : ℕ) ∧
    w734448 l * Real.log (q : ℕ) ≤ 2 * K.J
  w903153 : move 0 = 1
  w299417 : ∀ z, w989505 K q w734448 z →
    w587580 (w982874 (move z) frame) (G.v099498 dep z frame) K.π
  w994276 : w766658 K q Λ
  top : w380486 K q Λ frame
  w464261 : w224007 K q Λ frame w683768
  small : w634958 K q w734448 Λ frame

def w900112 {dep : ι → ℕ} {N : ℕ} (q : ℕ) (w892880 : ι → ℕ) (z : ι → ℤ)
    (E : w536022 dep → w131897 → ZMod N) : w536022 dep → w131897 → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.w036615.v153197 β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ w892880 (G.w036615.v153197 β) * E (β, true) ω

abbrev w539527 (A : v746865) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → w131897 → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit

def w092124 {dep : ι → ℕ} (s t : w036615 dep → ℝ≥0) : Prop :=
  (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace v235887
variable {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : v235887 K dep τ)

abbrev v732368 (z : ι → ℤ) : Prop := w989505 K a.q a.w734448 z

def w655499 (ω : ι → ℝ≥0) : Prop :=
  ∃ p : A.X a.q, (A.pl a.q).w907786 p = 0 ∧ w241653 K a.q a.Λ a.frame ω p ∧
    ∀ z, a.v732368 z → (∀ l, ω l ≠ τ l → z l = 0) →
      Real.log (a.q : ℕ) * dist (a.move z • p) p ≤ K.w717789 10 * K.J

def w736792 (x : G.v995607 dep (ι → ℤ)) : Prop := a.v732368 x.y ∧ w092124 x.s x.t

def w653858 (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := w620020.w653858 d a.q (a.move z •
    a.Λ) T

def w696550 (z : ι → ℤ) (s t : w036615 dep → ℝ≥0) (b : ℝ) : w539527 A n (w536022 dep) :=
  fun P E => (K.level.w530544 P (w900112 a.q a.w734448 z E) (G.wt dep s t)).step b

def w122264 (T : A.M.Sub Unit) (U : w539527 A n (w536022 dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.v968609 T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.level.w992336 (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, w239044 ((P : ℕ) ^ n) a.frame E (90 * K.π) → w919496.v560712 (A.red P T) (U P E) ≤ ϱ

def w454658 (U : w539527 A n (w536022 dep)) : Prop :=
  ∀ P ∈ K.level.w473136, P ≠ a.q → ∀ E, w369767 (fun ω α => E α ω) →
    ∀ h : w354531, (∀ α, w205776 h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E

structure v295377 where
  rep : (w036615 dep → ℝ≥0) → (w036615 dep → ℝ≥0) → A.M.F
  level : (w036615 dep → ℝ≥0) → (w036615 dep → ℝ≥0) → ℝ → ℤ
  w338160 : ∀ s t, A.w152852 (rep s t)
  rep_spec : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.w077889 (rep s t) ∧
    K.w876224 a.frame (G.wt dep s t) (rep s t) (K.w717789 60) 100 1 ∧
    d.D (rep s t) ≤
      K.w557612 a.w683768 (G.wt dep s t) + K.w717789 60 * K.w014017 * K.J ∧
    w225675 (rep s t).w219048 ≤ K.Q * K.w014017 ∧
    w620020.w680012 d a.q a.Λ (rep s t) ≤ 2 * K.w717789 9 * K.w014017 * K.J
  w281947 : ∀ s t b, b * K.w338779 ≤ level s t b ∧
    level s t b ≤ b * K.w338779 + 2 * K.w717789 4
  w039261 : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    -(K.w717789 4 * K.J) ≤ w620020.w653858 d a.q a.Λ ((rep s t).step (level s t b))

variable {a}

def v295377.w130487 (V : a.v295377) (x : G.v995607 dep (ι → ℤ)) : A.M.Sub Unit :=
  w620020.w861925 A (a.move x.y) ((V.rep x.s x.t).step (V.level x.s x.t x.β))

def v295377.w652067 (V : a.v295377) (x : G.v995607 dep (ι → ℤ)) :
    w539527 A n (w536022 dep) :=
  a.w696550 x.y x.s x.t (V.level x.s x.t x.β)

end v235887

end w403962.w816080
