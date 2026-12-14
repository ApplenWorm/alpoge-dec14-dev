import P.M49337
import P.M28987

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171)
open w439130.E.w816080 (w544844 w660530)
open w439130.G (w036615 w536022)

structure v479324 (A : v166225) (n : ℕ) where
  S : v501792 A n
  r : ℕ
  mon : Finset (Fin r) → A.v129527
  w588876 : mon ∅ = 1
  x : ℝ
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  w922789 : ℝ
  w085161 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  ρ₁ : ℕ
  k : ℕ
  j₀ : ℕ

class v190655 (σ : Type) where
  int : σ → Bool
def w737117 {X : Type} [MetricSpace X] [MulAction w354531 X] {σ : Type} [Fintype σ] (Z : σ → v936915) (pt : X) (φ : (σ → ℤ) → σ → ℤ)
    (p δ : ℝ) : Prop := ∃ g : w354531, w932892 (w060389 g Z) (v987712 φ Z) p ∧ dist (g • pt) pt ≤ δ
def w812860 {σ : Type} {r : ℕ} (φ : (σ → ℤ) → σ → ℤ) (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => if l.2 = ∅ then φ (fun α => v (α, ∅)) l.1 else v l
def w137006 {σ : Type} [DecidableEq σ] (α γ : σ) (u : ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + u * v γ)
def w759218 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0

namespace v479324
variable {A : v166225} {n : ℕ} (K : v479324 A n)
abbrev C : Type := Finset (Fin K.r)
def lam : ℝ := K.S.lam
def w485201 (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ
def row (b : Bool) (I : K.C) : A.v129527 := if b then (if I = ∅ then 1 else 0) else K.mon I
def val (c : K.C → ℤ) : A.v129527 := ∑ I, (c I : A.v129527) * K.mon I
def w581994 (σ : Type) [DecidableEq σ] [v190655 σ] (α : σ) (l : σ × K.C) : A.v129527 := if l.1 = α then K.row (v190655.int α) l.2 else 0
def v187697 (I : K.C) : ℝ := if I = ∅ then 0 else K.x
def r₀ : ℕ := ⌈2 * K.x / K.L⌉₊
def v687841 {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := max K.w922789 (z l.1 - K.v187697 l.2)
def v074912 (b : Bool) (z : ℝ) : Prop :=
  (b = true ∧ z = K.w922789) ∨ ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ (b = false → K.r₀ ≤ i) ∧ z = K.w085161 + i * K.L
def w654594 (t : ℝ) (I : K.C) : ℝ := if 3 * K.x ≤ t then K.J / (K.Q : ℝ) ^ 12 - K.v187697 I else -3 * K.J
def w143539 (c : ℕ) (y : A.M.F) : Prop := A.v011500 (c * K.ρ) (c * K.D₀) y
def w493815 (y : A.M.F) : Prop := A.v011500 K.ρ₀ K.D₁ y
def w698470 (y : A.M.F) : Prop := A.v011500 (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
def w765278 {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → v936915) (w : σ → 𝒜 → A.v129527) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.w143539 c y ∧ K.S.w710721 Z w a y e (i * K.π) (c * K.μ)
def v818239 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, w075803.v296260 n K.S.κ (fun j => a (α, j)) * z α

structure w306008 : Prop where
  w118401 : 100 ≤ K.Q
  w054410 : 0 < n
  w804391 : n ≤ K.Q
  w144903 : (K.Q : ℝ) ^ 60 ≤ K.J
  w571296 : (K.Q : ℝ) ^ 60 ≤ K.lam
  w927159 : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.v159054 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  w894435 : K.S.w894435 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.w392597 ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.w806956 ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  w456622 : 0 ≤ K.S.w456622 ∧ (K.Q : ℝ) ^ 20 * K.S.w456622 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤ K.S.η * K.μ
  w654594 : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  w987722 : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.w794754 - K.w922789) ≤ K.π
  w846178 : 1 ≤ K.w922789 ∧ 0 ≤ K.S.w794754 ∧ K.w922789 + K.S.w794754 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.w922789 ≤ K.w085161 ∧ K.w085161 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  w247121 : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤ Real.exp K.w922789 ∧
    w993491 K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  w456294 : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧ 6 * √(K.ρ₀ : ℝ) ≤ K.w485201 60
  field : w848556 A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, w168457 (K.mon I) ≤ K.v187697 I
  flat : 3 * K.x ≤ w399445 n A.F ∧ 3 * K.x ≤ K.J
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
def w939200 : Prop := ∀ (b : Bool) (z : ℝ) (j : Fin n) (V : K.C → v936915), K.v074912 b z →
  w931289 V (fun I => max K.w922789 (z - K.v187697 I)) 0 →
  ∃ y, A.v011500 K.ρ₁ (((j : ℕ) + 1) * K.S.κ * z + K.w485201 90 * K.lam * K.J) y ∧
    K.S.w710721 V (fun _ : Unit => K.row b) (Pi.single ((), j) 1) y (K.w485201 90) (100 * K.π) (K.μ / (K.Q : ℝ) ^ 20)
def w453367 : Prop := ∀ (y : A.v129527) (z : ℝ), w780992 n y → w168457 y ≤ z → 2 * K.x ≤ z → ∃ c : K.C → ℤ, y = K.val c ∧
  (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + K.J / (K.Q : ℝ) ^ 13 - K.x)
structure Std : Prop where
  num : K.w306008
  one : K.w939200
  w986325 : K.w453367
end v479324

variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : v190655 (w536022 dep) := ⟨Prod.snd⟩
structure v088177 (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  w559634 : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (w036615 dep) ≤ K.Q

section w109213
variable (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev w001217 : Type := w036615 dep × Fin (K.Q ^ 13 + 1)
abbrev w529675 : Type := w001217 K dep ⊕ w536022 dep
def v153280 (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def top (l : ι) : ℕ := max (v153280 K τ l) K.r₀
def w473205 (β : w036615 dep) : ℕ → w529675 K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ (top K τ (G.w036615.v153197 β) - (i + 1)))
def v115716 : w529675 K dep → ℝ
  | .inl x => K.w085161 + ((top K τ (G.w036615.v153197 x.1) - x.2 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.w085161
  | .inr (_, true) => K.w922789
def w959806 (x : w001217 K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) < top K τ (G.w036615.v153197 x.1.1) then w544844 (G.w036615.v879376 x.1.1) (top K τ (G.w036615.v153197 x.1.1) - x.1.2) x.2 else 0
def v604374 : w529675 K dep × Fin n → ℝ≥0
  | (.inl x, j) => w959806 K dep τ (x, j)
  | (.inr _, _) => 0
def w656684 : w529675 K dep × Fin n → ℝ≥0
  | (.inl x, j) => w959806 K dep τ (x, j)
  | (.inr (β, false), j) => w544844 (G.w036615.v879376 β) 0 j
  | (.inr (_, true), _) => 0
def v929462 : w536022 dep → w529675 K dep
  | (β, false) => w473205 K dep τ β (top K τ (G.w036615.v153197 β))
  | (β, true) => .inr (β, true)
def w456816 (ω : ι → ℝ≥0) : w536022 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β) then w544844 (G.w036615.v879376 β) (v153280 K τ (G.w036615.v153197 β)) j else 0
  | ((_, false), _) => 0
def w767357 (ω : ι → ℝ≥0) : w529675 K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => w456816 K dep τ ω (x, j)
def w318681 (u : ℤ) (v : w529675 K dep → ℤ) : w529675 K dep → ℤ
  | .inl x => if (x.2 : ℕ) < top K τ (G.w036615.v153197 x.1) then ∑ k ∈ Finset.range (top K τ (G.w036615.v153197 x.1) - x.2 + 1),
      u ^ (top K τ (G.w036615.v153197 x.1) - x.2 - k) * v (w473205 K dep τ x.1 k) else v (.inl x)
  | .inr x => v (.inr x)

instance : v190655 (w001217 K dep) := ⟨fun x => decide ((x.2 : ℕ) ≠ 0)⟩
instance : v190655 (w529675 K dep) := ⟨Sum.elim v190655.int fun _ => true⟩
def w642389 (z : ι → K.C → ℤ) : (w529675 K dep × K.C → ℤ) → w529675 K dep × K.C → ℤ :=
  w759218 (fun β : w036615 dep => v929462 K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.w036615.v153197 β)
def w950052 (y : ι → K.C → ℤ) : (w529675 K dep × K.C → ℤ) → w529675 K dep × K.C → ℤ :=
  w759218 (fun β : w036615 dep => (Sum.inr (β, false) : w529675 K dep)) (fun β => .inr (β, true)) fun β => y (G.w036615.v153197 β)
def w093002 (z : ι → K.C → ℤ) : (w536022 dep × K.C → ℤ) → w536022 dep × K.C → ℤ :=
  w759218 (fun β : w036615 dep => ((β, false) : w536022 dep)) (fun β => (β, true)) fun β => z (G.w036615.v153197 β)
def w346892 (z : ι → K.C → ℤ) : w536022 dep → w536022 dep × K.C → A.v129527 := G.v099498 dep (fun l => K.val (z l)) (K.w581994 (w536022 dep))

structure v162585 where
  I₀ : Finset v642603
  I : Finset v642603
  I' : Finset v642603
  Z : w529675 K dep × K.C → v936915
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  U : ℕ → A.M.F
  h : ℕ → w354531
  w821279 : Disjoint I I'
  w279447 : ∀ x c, DependsOn (Z (.inl x, c)) (I : Set v642603)
  w993046 : ∀ x, DependsOn (Z (.inr x, ∅)) (I' : Set v642603)
  side : I₀ ⊆ I ∧ (∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set v642603)) ∧ ∀ l, w746031 I₀ (h l)
  w024166 : w931289 Z (K.v687841 (v115716 K dep τ)) 0
  w495615 : w931289 (Z ∘ Prod.map (v929462 K dep τ) id) (K.v687841 (v115716 K dep τ ∘ v929462 K dep τ)) 0
  w370594 : K.w765278 (Z ∘ Prod.map Sum.inl id) (K.w581994 (w001217 K dep)) (w959806 K dep τ) y₀ (K.w485201 60) 100 1
  w595336 : K.w765278 Z (K.w581994 _) (v604374 K dep τ) y₀ (K.w485201 60) 100 1
  w377796 : K.w493815 yp ∧ K.w765278 Z (K.w581994 _) (w656684 K dep τ) yp (K.w485201 60) 100 1
  w000284 : ∀ ω, K.w765278 (Z ∘ Prod.map (v929462 K dep τ) id) (K.w581994 (w536022 dep)) (w456816 K dep τ ω) (Θ ω) (K.w485201 60) 100 1
  w801304 : ∀ ω, K.w765278 Z (K.w581994 _) (w767357 K dep τ ω) (Θ ω) (K.w485201 60) 100 1
  w427422 : U 0 = y₀ ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧ ∀ l ≤ K.j₀, K.w143539 (K.Q ^ 43) (U l) ∧
    w225675 (U l).w219048 ≤ √2 ^ l * w113447 K.S (v604374 K dep τ) 0 + 2 ^ l * (2 * K.w485201 60)
variable {K dep τ}
def v162585.F (R : v162585 K dep τ) : w536022 dep × K.C → v936915 := R.Z ∘ Prod.map (v929462 K dep τ) id
def v162585.v749107 (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.v132842 q).v885041 ((m : ℝ≥0) • R.y₀)
def v162585.w752587 (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.v132842 q).v885041 ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure w767388 (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.w922789
  step : ∀ (β : w036615 dep) (i : ℕ), i + 1 ≤ top K τ (G.w036615.v153197 β) → w737117 (X := A.X q) R.Z ((A.v132842 q).v885041 ((m : ℝ≥0) • R.yp))
    (w812860 (w137006 (w473205 K dep τ β (i + 1)) (w473205 K dep τ β i) (((q : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20) (m * K.w485201 59)
  merge : ∀ l < K.j₀, A.B.v345744 q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
    A.B.v345744 q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η
def v162585.v599355 (R : v162585 K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.B.v345744 q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def v162585.w348885 (R : v162585 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  w737117 R.Z (R.v749107 q m) (w812860 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m))) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end w109213

section Laws
variable (K : v479324 A n) {dep : ι → ℕ} (q : Nat.Primes) (w892880 : ι → ℕ) (Λ : A.X q) (F : w536022 dep × K.C → v936915)
def w878527 (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ w892880 l * Real.exp (K.w654594 (w892880 l * Real.log (q : ℕ)) I))
def w885145 (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ,
  (∀ l I, |(y l I : ℝ)| ≤ if I = ∅ then Real.exp (K.w654594 (w892880 l * Real.log (q : ℕ)) ∅) else 0) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ w892880 l
def w108645 : Prop := Real.log (q : ℕ) * dist Λ v887503.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def w761396 : Prop := ∀ (y : A.M.F) (e : ℝ), K.w698470 y → 0 ≤ e → K.S.w836350 F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.w781854 q Λ y ≤ K.w485201 10 * K.J * w225675 y.w219048 + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.w485201 40 * K.J
def w224007 (w975828 : w536022 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : w036615 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.w765278 F (K.w581994 (w536022 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.w485201 50) 10 (K.Q ^ 10) →
  N * (K.v818239 w975828 (G.wt dep s t) - K.w485201 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.v132842 q).b y Λ
def w503892 : Prop := ∀ z, w885145 K q w892880 z →
  ∃ h : w354531, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.w485201 10 * K.J ∧ w932892 (w060389 h F) (v987712 (w093002 K dep z) F) K.π
def w257245 (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.w765278 F (K.w581994 (w536022 dep)) (G.wt dep 0 fun β => ω (G.w036615.v153197 β)) x (K.w485201 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (w225675 x.w219048 + K.w485201 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.v132842 q).b v Λ + K.J * w530770 v.w219048 x.w219048 - K.w485201 10 * K.J * w225675 v.w219048 ≤ Real.log (q : ℕ) * (A.v132842 q).b v p
end Laws

structure v235887 (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : w536022 dep × K.C → v936915
  w975828 : w536022 dep → ℝ
  w892880 : ι → ℕ
  mv : (ι → K.C → ℤ) → w354531
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  w907786 : (A.v132842 q).w907786 Λ = 0
  w024166 : w931289 F (K.v687841 w975828) 0
  size : ∀ α, K.v074912 α.2 (w975828 α) ∧ K.w922789 ≤ w975828 α
  w382937 : ∀ l, τ l * K.J ≤ w892880 l * Real.log (q : ℕ) ∧ w892880 l * Real.log (q : ℕ) ≤ 2 * K.J
  w396783 : mv 0 = 1
  w616100 : ∀ z, w878527 K q w892880 2 z → w932892 (w060389 (mv z) F) (v987712 (w093002 K dep z) F) K.π
  w994276 : w108645 K q Λ
  top : w761396 K q Λ F
  w464261 : w224007 K q Λ F w975828
  small : w503892 K q w892880 Λ F

abbrev w077784 (K : v479324 A n) (dep : ι → ℕ) := ∀ P : A.w682678, w648824 A n P (w536022 dep × K.C) → (A.v163401 P).M.Sub Unit
def w411932 (K : v479324 A n) {dep : ι → ℕ} (z : ι → K.C → ℤ) (s t : w036615 dep → ℝ≥0) (b : ℝ) : w077784 K dep :=
  fun P E => (K.S.v749107 (w346892 K dep z) (G.wt dep s t) P E).step b
def w021609 {K : v479324 A n} {dep : ι → ℕ} (U : w077784 K dep) : Prop := ∀ P ∈ K.S.W, ∀ E, w369767 (fun ω α => E α ω) →
  ∀ h : w354531, (∀ α, w205776 h (E α) = E α) → ((A.v163401 P).act.hom h).app Unit (U P E) = U P E

namespace v235887
variable {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : v235887 K dep τ)
abbrev w668408 (z : ι → K.C → ℤ) : Prop := w878527 K a.q a.w892880 1 z
def w769482 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.v132842 a.q).w907786 p = 0 ∧ w257245 K a.q a.Λ a.F ω p ∧
  ∀ z, a.w668408 z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.w485201 10 * K.J
def v364617 (x : G.v995607 dep (ι → K.C → ℤ)) : Prop := a.w668408 x.y ∧ w660530 x.s x.t
def v494687 (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.w389865 a.q (a.mv z • a.Λ) T
def w059462 (T : A.M.Sub Unit) (U : w077784 K dep) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.v968609 T ∧ -A.v957260 T + 4 ≤ c * K.D₀ ∧ K.S.w953472 (c * K.μ) fun P =>
    ∀ E, w395727 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → w919496.v560712 (A.v040221 P T) (U P E) ≤ ϱ
structure w516549 where
  x : (w036615 dep → ℝ≥0) → (w036615 dep → ℝ≥0) → A.M.F
  w499190 : (w036615 dep → ℝ≥0) → (w036615 dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.w152852 (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.w493815 (x s t) ∧ K.w765278 a.F (K.w581994 (w536022 dep)) (G.wt dep s t) (x s t) (K.w485201 60) 100 1 ∧
    A.D (x s t) ≤ K.v818239 a.w975828 (G.wt dep s t) + K.w485201 60 * K.lam * K.J ∧ w225675 (x s t).w219048 ≤ K.Q * K.lam ∧
    A.w781854 a.q a.Λ (x s t) ≤ 2 * K.w485201 9 * K.lam * K.J
  w247121 : ∀ s t b, b * K.sig ≤ w499190 s t b ∧ w499190 s t b ≤ b * K.sig + 2 * K.w485201 4
  w983705 : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.w485201 4 * K.J) ≤ A.w389865 a.q a.Λ ((x s t).step (w499190 s t b))
variable {a}
def w516549.val (V : a.w516549) (x : G.v995607 dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.w362792 (a.mv x.y) ((V.x x.s x.t).step (V.w499190 x.s x.t x.β))
def w516549.w253013 (V : a.w516549) (x : G.v995607 dep (ι → K.C → ℤ)) : w077784 K dep := w411932 K x.y x.s x.t (V.w499190 x.s x.t x.β)
end v235887

end w439130.w906888.w682013.v992012
