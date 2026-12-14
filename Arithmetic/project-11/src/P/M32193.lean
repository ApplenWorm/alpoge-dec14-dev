import P.M63113
import P.M23956
import P.M84161
import P.M58324
import P.M91281
import P.M22662
import P.M30832

open scoped NNReal BigOperators
noncomputable section
namespace w403962
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

structure w361980 {A : v746865} (d : v622112 A) (n : ℕ) where
  w888671 : ℝ
  w872210 : d.w339979 w888671
  w473136 : Finset Nat.Primes
  w475238 : ℕ
  w768481 : ℝ
  w535101 : ∀ P ∈ w473136, w475238 ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ w768481
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  w963999 : 0 ≤ κ
  w199728 : ℝ
  w515110 : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n
  w530544 : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n
  w026591 : ∀ P ∈ w473136, w216828 (w515110 P) κ κ₁ lam
  w934632 : ∀ P ∈ w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    w369767 (fun ω α => E α ω) → w515110 P (fun α ω => β α * E α ω) a = w515110 P E a
  isExact : ∀ P ∈ w473136, w560388.v307400 (w530544 P) κ'
  w716270 : ∀ P ∈ w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → dist (w530544 P E a) (w515110 P E a) ≤ w199728 * ∑ q, (a q : ℝ)
  w249695 : ℕ → ℝ → ℝ
  w305037 : ∀ P ∈ w473136, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → w004246 (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ w475238 → w151421 (w515110 P) κ α γ a k (w249695 k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  w261875 : ∀ z ∈ sizes, 0 ≤ z
  w854715 : ℕ
  w355152 : ℝ
  w192396 : ℝ
  w262189 : ℝ
  w954447 : ℝ
  lift : ℝ → Fin n → A.M.F
  lift_spec : ∀ z ∈ sizes, ∀ j : Fin n, A.w152852 (lift z j) ∧ w904492.w327685 (lift z j) w854715 ∧
    d.D (lift z j) ≤ (1 + w355152) * ((j : ℕ) + 1) * κ * z + w192396 ∧
    ∀ P ∈ w473136, ∃ E, w239044 ((P : ℕ) ^ n) (fun _ : Unit => w080701.v339805 z 0) E w954447 ∧
      dist (A.w420401 P (lift z j)) (w515110 P E (Pi.single ((), j) 1)) ≤ w262189
  w128037 : ℕ
  w710886 : ℝ
  η : ℝ
  w366885 : 1 ≤ w128037
  w890138 : 0 < η

namespace w361980
variable {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n)

def w623600 (y : A.M.F) : Prop := A.w152852 y ∧ w904492.w327685 y S.w128037 ∧ d.D y ≤ S.w710886

def w068945 : ℝ := 4 * (S.w710886 + S.w888671 * (S.w128037 : ℝ) ^ 2) / S.η

def w675907 : ℝ := √(8 * S.w128037 * S.η)

def w565653 (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.w768481))

def w992336 (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.w473136, P ∉ B → q P

end w361980

variable {A : v746865} {d : v622112 A} {n : ℕ}

structure w222001 (S : w361980 d n) (b : ℕ) (J t : ℝ) : Prop where
  w300989 : J ^ 9 / 2 ≤ S.w473136.card
  w110781 : ∀ P ∈ S.w473136, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  w475238 : J ^ 10 ≤ S.w475238
  w768481 : S.w768481 = 11 * t
  w888671 : S.w888671 ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  w001460 : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧
    S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  w199728 : 0 ≤ S.w199728 ∧ S.w199728 ≤ √(2 * n) * S.lam / t ^ 2
  w249695 : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J →
    0 ≤ S.w249695 k s ∧ S.w249695 k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  w854715 : (S.w854715 : ℝ) ≤ t ^ (b + 5)
  w355152 : S.w355152 = 3 / √(t)
  w192396 : 0 ≤ S.w192396 ∧ S.w192396 ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  w262189 : S.w262189 ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  w954447 : 0 ≤ S.w954447 ∧ S.w954447 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  w128037 : S.w128037 = ⌊J ^ (1 / 4 : ℝ)⌋₊
  w710886 : S.w710886 = J ^ 3
  η : S.η = J⁻¹ ^ 2

end w403962
