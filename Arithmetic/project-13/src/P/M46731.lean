import P.M07047
import P.M75260
import P.M84161
import P.M58324
import P.M91281
import P.M22662
import P.M30832

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

structure w143928 {A : v746865} (d : v622112 A) (n : ℕ) where
  c₀ : ℝ
  hA : d.w339979 c₀
  W : Finset Nat.Primes
  pmin : ℕ
  w794754 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ w794754
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  w963999 : 0 ≤ κ
  w417174 : ℝ
  ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n
  w870895 : ∀ P ∈ W, w216828 (ζ P) κ κ₁ lam
  unit : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), w369767 (fun ω α => E α ω) →
        ζ P (fun α ω => β α * E α ω) a = ζ P E a
  exact : ∀ P ∈ W, w560388.v307400 (ζ' P) κ'
  w305471 : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((P : ℕ) ^ n))
      (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → dist (ζ' P E a) (ζ P E a) ≤ w417174 * ∑ q, (a q : ℝ)
  w553183 : ℕ → ℝ → ℝ
  w246440 : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0)
      (k : ℕ), α ≠ γ →
    w004246 (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ pmin →
        w151421 (ζ P) κ α γ a k (w553183 k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  w261875 : ∀ z ∈ sizes, 0 ≤ z
  w397178 : ℕ
  hL : ℝ
  w967804 : ℝ
  eL : ℝ
  w004169 : ℝ
  lift : ℝ → Fin n → A.M.F
  w260177 : ∀ z ∈ sizes, ∀ j : Fin n, A.w152852 (lift z j) ∧ w904492.w327685 (lift z j) w397178 ∧
    d.D (lift z j) ≤ (1 + hL) * ((j : ℕ) + 1) * κ * z + w967804 ∧
    ∀ P ∈ W, ∃ E, w395727 ((P : ℕ) ^ n) (fun _ : Unit => w080701.v339805 z 0) E w004169 ∧
      dist (A.w420401 P (lift z j)) (ζ P E (Pi.single ((), j) 1)) ≤ eL
  w392597 : ℕ
  w806956 : ℝ
  η : ℝ
  one_le : 1 ≤ w392597
  w890138 : 0 < η

namespace w143928
variable {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n)

def w135607 (y : A.M.F) : Prop := A.w152852 y ∧ w904492.w327685 y S.w392597 ∧ d.D y ≤ S.w806956
def w456622 : ℝ := 4 * (S.w806956 + S.c₀ * (S.w392597 : ℝ) ^ 2) / S.η
def v159054 : ℝ := √(8 * S.w392597 * S.η)
def w176568 (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.w794754))
def w953472 (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → q P
end w143928

variable {A : v746865} {d : v622112 A} {n : ℕ}
structure v037641 (S : w143928 d n) (b : ℕ) (J t : ℝ) : Prop where
  card : J ^ 9 / 2 ≤ S.W.card
  w247121 : ∀ P ∈ S.W, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  pmin : J ^ 10 ≤ S.pmin
  w794754 : S.w794754 = 11 * t
  c₀ : S.c₀ ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  w927159 : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧ S.κ' ≤
          2 / 5 * (S.lam : ℝ) ^ 2
  w417174 : 0 ≤ S.w417174 ∧ S.w417174 ≤ √(2 * n) * S.lam / t ^ 2
  w553183 : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J → 0 ≤ S.w553183 k s ∧ S.w553183 k s ≤
          n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  w397178 : (S.w397178 : ℝ) ≤ t ^ (b + 5)
  hL : S.hL = 3 / √(t)
  w967804 : 0 ≤ S.w967804 ∧ S.w967804 ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  eL : S.eL ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  w004169 : 0 ≤ S.w004169 ∧ S.w004169 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  w392597 : S.w392597 = ⌊J ^ (1 / 4 : ℝ)⌋₊
  w806956 : S.w806956 = J ^ 3
  η : S.η = J⁻¹ ^ 2
end w439130.E
