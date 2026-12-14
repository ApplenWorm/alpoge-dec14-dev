import P.M38138
import P.M24585
import P.M99433
import P.M18426

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466

structure w444176 {A : v746865} (d : v622112 A) (n : ℕ) where
  level : w361980 d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  w544112 : ℝ
  w070873 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def w975189 {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → w226370) : τ → w226370 :=
  fun β ω => φ (fun α => Z α ω) β

def w582202 {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ)
    (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0

def w180949 {B σ : Type} (top bot : B → σ) : Prop :=
  Function.Injective top ∧ ∀ β β', top β ≠ bot β'

def w110946 {A : v746865} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → w226370)
    (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : w354531, w587580 (w982874 g Z) (w975189 φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace w444176
variable {A : v746865} {d : v622112 A} {n : ℕ} (K : w444176 d n)

def w014017 : ℝ := K.level.lam

def w717789 (i : ℕ) : ℝ := K.level.lam / (K.Q : ℝ) ^ i

def w861225 : ℝ := K.J / (K.Q : ℝ) ^ 13

def w338779 : ℝ := √K.level.κ'

def w113098 (c : ℕ) (y : A.M.F) : Prop :=
  A.w152852 y ∧ w904492.w327685 y (c * K.ρ) ∧ d.D y ≤ c * K.D₀

def w077889 (y : A.M.F) : Prop := w904492.w327685 y K.ρ₀ ∧ d.D y ≤ K.D₁

def w410513 (y : A.M.F) : Prop :=
  A.w152852 y ∧ w904492.w327685 y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀

def w876224 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.w113098 c y ∧ w982958.w660772 K.level Z a y e (i * K.π) (c * K.μ)

def w557612 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, w075803.v296260 n K.level.κ (fun j => a (α, j)) * z α

structure w919035 : Prop where
  w118401 : 100 ≤ K.Q
  w054410 : 0 < n
  w804391 : n ≤ K.Q
  w144903 : (K.Q : ℝ) ^ 60 ≤ K.J
  w212723 : (K.Q : ℝ) ^ 60 ≤ K.w014017
  w001460 : K.w014017 ^ 2 / 3 ≤ K.level.κ ∧ K.level.κ ≤ K.level.κ' ∧
    K.level.κ' ≤ 2 / 5 * K.w014017 ^ 2
  w598881 : 0 ≤ K.level.w199728 ∧ K.level.w199728 * (K.Q : ℝ) ^ 2 ≤ K.w717789 60
  trace : K.level.w675907 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.level.η ≤ 1 / (K.Q : ℝ) ^ 60
  w194281 : 2 * K.level.w888671 * (K.level.w128037 : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.level.w128037 ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.level.w710886 ∧
      K.J ≤ K.D₀ ∧
    K.w014017 ≤ K.ρ
  w456622 : 0 ≤ K.level.w068945 ∧ K.level.w068945 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.level.η * K.μ
  w654594 : (K.Q : ℝ) ^ 60 * K.μ < K.level.w473136.card
  w987722 : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.w544112) ≤ K.π ∧
    (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.w768481 - K.w544112) ≤ K.π
  w169921 : 0 ≤ K.w544112 ∧ 0 ≤ K.level.w768481 ∧ K.w544112 + K.level.w768481 ≤ K.J / (K.Q
      : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.w544112 ≤ K.w070873 ∧ K.w070873 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  w911584 : K.w544112 ∈ K.level.sizes ∧
    ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.w070873 + i * K.w861225 ∈ K.level.sizes
  w599225 : ∀ P ∈ K.level.w473136, K.w014017 ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def w059216 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ w301791 (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 →
    ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
    ∃ y, K.w077889 y ∧ K.w876224 Z a y (K.w717789 60) 100 1 ∧
      d.D y ≤ K.w557612 z a + K.w717789 60 * K.w014017 * K.J

structure w325583 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (z : σ → ℝ)
    (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) : Prop where
  w024166 : w265253 Z z 0
  w641148 : ∀ δ, K.w544112 ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  w938749 : z γ + K.w544112 ≤ z α
  w456294 : K.w077889 y
  rep : K.w876224 Z a y (K.w717789 60) 100 1
  w903596 : w004246 (fun j => a (α, j)) fun j => a (γ, j)
  sum_le : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28

def w007501 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.w325583 Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J →
      K.w876224 (w626543 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.w717789 60)) 98 2)
          ∧
    K.level.w992336 K.μ fun q => ∀ m : ℕ, dist ((A.pl q).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.w717789 60

def w291762 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → w226370) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.w325583 Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.w876224 (w626543 Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s)
        (K.k * (2 * K.w717789 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * w683092.w996999 A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤
        K.k * d.D y - d.D (h 0) + K.J

structure w141924 : Prop where
  w322204 : K.w919035
  w566949 : K.w059216
  w445529 : K.w007501
  w824416 : K.w291762

end w444176

def w227886 (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2

open Classical in
def w799146 (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image
    fun i : ℕ => w227886 J t Q + i * (J / (Q : ℝ) ^ 13))

def w942212 {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) (b : ℕ) (J t : ℝ) (Q : ℕ)
    :
    w444176 d n where
  level := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  w544112 := t ^ 2
  w070873 := w227886 J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122

structure w062365 {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) (b C : ℕ) (J t : ℝ)
    (Q : ℕ) : Prop where
  num : w222001 S b J t
  w641148 : w799988 n b C S.w888671 J t
  w118401 : 100 ≤ Q
  w054410 : 0 < n
  w804391 : n ≤ Q
  w115822 : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = w799146 J t Q

end w403962.w816080
