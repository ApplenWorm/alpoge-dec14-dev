import P.M46731
import P.M91498
import P.M54543
import P.M38138

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400

structure v479324 {A : v746865} (d : v622112 A) (n : ℕ) where
  S : w143928 d n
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
  k : ℕ

def v987712 {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → v936915) : τ → v936915 := fun β ω => φ (fun α => Z α ω) β
def w628006 {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def v405171 {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'
def w737117 {A : v746865} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → v936915) (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : w354531, w932892 (w060389 g Z) (v987712 φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace v479324
variable {A : v746865} {d : v622112 A} {n : ℕ} (K : v479324 d n)
def lam : ℝ := K.S.lam
def w485201 (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ'
def w143539 (c : ℕ) (y : A.M.F) : Prop := A.w152852 y ∧ w904492.w327685 y (c * K.ρ) ∧ d.D y ≤ c * K.D₀
def w493815 (y : A.M.F) : Prop := w904492.w327685 y K.ρ₀ ∧ d.D y ≤ K.D₁
def w698470 (y : A.M.F) : Prop := A.w152852 y ∧ w904492.w327685 y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀
def w765278 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → v936915) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.w143539 c y ∧ w710721 K.S Z a y e (i * K.π) (c * K.μ)
def v818239 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, w075803.v296260 n K.S.κ (fun j => a (α, j)) * z α

structure w306008 : Prop where
  w118401 : 100 ≤ K.Q
  w054410 : 0 < n
  w804391 : n ≤ K.Q
  w144903 : (K.Q : ℝ) ^ 60 ≤ K.J
  w571296 : (K.Q : ℝ) ^ 60 ≤ K.lam
  w927159 : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ K.S.κ' ∧ K.S.κ' ≤ 2 / 5 * K.lam ^ 2
  w417174 : 0 ≤ K.S.w417174 ∧ K.S.w417174 * (K.Q : ℝ) ^ 2 ≤ K.w485201 60
  tr : K.S.v159054 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  w894435 : 2 * K.S.c₀ * (K.S.w392597 : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.S.w392597 ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.S.w806956 ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  w456622 : 0 ≤ K.S.w456622 ∧ K.S.w456622 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ
  w654594 : (K.Q : ℝ) ^ 60 * K.μ < K.S.W.card
  w987722 : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.w922789) ≤ K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.w794754 - K.w922789) ≤ K.π
  w846178 : 0 ≤ K.w922789 ∧ 0 ≤ K.S.w794754 ∧ K.w922789 + K.S.w794754 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.w922789 ≤ K.w085161 ∧ K.w085161 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  sizes : K.w922789 ∈ K.S.sizes ∧ ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.w085161 + i * K.L ∈ K.S.sizes
  w247121 : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def w863981 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → v936915) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  (∀ α, z α ∈ K.S.sizes ∧ v686540 (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.w493815 y ∧ K.w765278 Z a y (K.w485201 60) 100 1 ∧ d.D y ≤ K.v818239 z a + K.w485201 60 * K.lam * K.J
structure w895110 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → v936915) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) : Prop where
  w024166 : w931289 Z z 0
  w641148 : ∀ δ, K.w922789 ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  w938749 : z γ + K.w922789 ≤ z α
  w456294 : K.w493815 y
  w460362 : K.w765278 Z a y (K.w485201 60) 100 1
  w281353 : w004246 (fun j => a (α, j)) fun j => a (γ, j)
  sum : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28
def w132816 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → v936915) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.w895110 Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J → K.w765278 (w519805 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.w485201 60)) 98 2) ∧
    K.S.w953472 K.μ fun q => ∀ m : ℕ, dist ((A.pl q).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).v885041 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.w485201 60
def w755092 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → v936915) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.w895110 Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.w765278 (w519805 Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s) (K.k * (2 * K.w485201 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * w175802.w862484 A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (h 0) + K.J
structure Std : Prop where
  num : K.w306008
  w580912 : K.w863981
  step : K.w132816
  con : K.w755092
end v479324

def w241240 (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2
open Classical in
def w652585 (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => w241240 J t Q + i * (J / (Q : ℝ) ^ 13))
def w997149 {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (b : ℕ) (J t : ℝ) (Q : ℕ) : v479324 d n where
  S := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  w922789 := t ^ 2
  w085161 := w241240 J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122
structure v930451 {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ) : Prop where
  num : v037641 S b J t
  w641148 : w524132 n b C S.c₀ J t
  w118401 : 100 ≤ Q
  w054410 : 0 < n
  w804391 : n ≤ Q
  w115822 : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = w652585 J t Q

end w439130.E.w816080
