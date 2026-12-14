import P.M27798
import P.M39810
import P.M32193
import P.M70215

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w790156
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

structure w178017 {A : v746865} (d : v622112 A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  t : ℝ
  hA : d.w339979 c₀
  w886819 : w403962.w799988 n b C c₀ J t
  ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n
  w647818 : w556548 d b C J t (w757148 (1 / 2) (v066965 t) (t ^ b)) ζ
  w453731 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    w560388.w480668.w703644 (v066965 t) (w757148 (1 / 2) (v066965 t) (t ^ b)) (w682037 b t) (ζ' P) (ζ P)

def w178017.Λ {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n) : Finset ℝ := w757148 (1 / 2) (v066965 W.t) (W.t ^ W.b)

def w400157 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (w757149 : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.w152852 y ∧ w904492.w327685 y ⌊W.t ^ (W.b + 5)⌋₊) ∧ w381683 d W.c₀ W.b W.C W.J W.t (w927159 W.t W.Λ) W.ζ j z (w080701.v339805 z 0) y w757149 err

def w392624 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n),
  ((w682037 W.b W.t : ℕ) : ℝ) ^ 2 / 3 ≤ w927159 W.t W.Λ ∧ w927159 W.t W.Λ ≤ w560388.w262536 (v066965 W.t) W.Λ ∧
  w560388.w262536 (v066965 W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * w927159 W.t W.Λ ∧
  w560388.w262536 (v066965 W.t) W.Λ ≤ 2 / 5 * ((w682037 W.b W.t : ℕ) : ℝ) ^ 2

namespace w178017
variable {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n)
def w690414 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def w676101 : ℝ := 3 / √W.t
def w513643 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def w302694 : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def w721885 : ℝ := √(2 * n) * v066965 W.t * (w682037 W.b W.t : ℝ)
def w832852 (k : ℕ) (s : ℝ) : ℝ := v066965 W.t * (n * w927159 W.t W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (w682037 W.b W.t : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end w178017

def w950883 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.w152852 y ∧ w904492.w327685 y W.w690414 ∧ d.D y ≤ (1 + W.w676101) * ((j : ℕ) + 1) * w927159 W.t W.Λ * z + W.w513643 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * w473136 W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ w403962.w515762 W.J, P ∉ B → ∃ E, w403962.w239044 ((P : ℕ) ^ n) (fun _ : Unit => w080701.v339805 z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.w420401 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.w302694
def w448445 : Prop := w400157 → w950883

def w785344 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n),
  (∀ P ∈ w403962.w515762 W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    w004246 (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    w151421 (W.ζ P) (w927159 W.t W.Λ) α γ a k (W.w832852 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.w832852 k s ∧ W.w832852 k s ≤ n * ((w682037 W.b W.t : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def w348057 : Prop := w403962.w530430 → w785344

def w669118 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n), ∀ P ∈ w403962.w515762 W.J,
  w216828 (W.ζ P) (w927159 W.t W.Λ) (w394330 W.t W.Λ) (w682037 W.b W.t) ∧
  w560388.v307400 (W.ζ' P) (w560388.w262536 (v066965 W.t) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.w721885 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    w369767 (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def w317744 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w178017 d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : w403962.w361980 d n, w403962.w222001 S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.w888671 = W.c₀ ∧ S.w515110 = W.ζ ∧ S.w530544 = W.ζ'

def w781066 : Prop := w403962.w134399 → w950883 → w785344 → w669118 → w392624 → w317744

end w439130.E.w790156
