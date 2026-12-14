module

public import P.M52190
public import P.M82434

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

structure w698470 (c : ℕ) (sc : w816080) (g : w566519) (S z : ℝ) : Prop where
  w654594 : w111917 c sc g
  w297860 : 100 ≤ z
  w687568 : z ≤ S
  w247389 : S ^ c ≤ sc.T
  w804391 : (sc.n : ℝ) ≤ z
  w746105 : sc.n * Real.log sc.Y ≤ z
  w755441 : (g.K : ℝ) ≤ S
  w419725 : Real.exp (g.K * g.η) ≤ 2
  w551512 : g.η ≤ (z ^ 3)⁻¹
  w919198 : (g.β * sc.T) ^ c ≤ sc.G

def w942090 (n : ℕ) (a : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ)

def w887499 (sc : w816080) (g : w566519) : ℝ := sc.n * g.β * Real.exp (g.K * g.η)

def _root_.w883580.v088177.w067508 {g : w566519} (s : v088177 g) : ℝ :=
  ∑ i ∈ Finset.range g.K, g.η * s.φ i * (s.f i * (g.β * Real.exp (i * g.η)))

structure Frame {σ : Type} [Fintype σ] (c : ℕ) (sc : w816080) (g : w566519) (S z : ℝ) (N : ℕ)
    (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) : Prop where
  card_le : (Fintype.card σ : ℝ) ≤ S
  w265841 : S ^ 20 ≤ N
  w880545 : (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ)
  tiles : ∀ α, g.w616240 (a α)
  w131027 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α
  w221366 : ∀ α, Real.log (q α) ≤ z
  w594112 : ∀ α, Ω α ∣ q α
  w394479 : ∀ α, sc.T ^ c * Ω α ≤ q α
  w535265 : ∀ α, (q α : ℝ) ≤ 2 * sc.T ^ c * Ω α

def w484347 {σ : Type} [DecidableEq σ] {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (α : σ) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j => α ∈ A j), (Q j : ℕ)

variable (w : w178017)

def _root_.w883580.w178017.w726261 (P : Nat.Primes) (y z : w.A.M.F) : ℝ := (w.A.pl P).b y ((w.A.pl P).v885041 z)

variable {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

def _root_.w883580.w178017.w300709 (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α))
    (X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) : w.A.M.F :=
  w.v377735 (fun k : σ × Fin N => J k.1) X

def _root_.w883580.w178017.v017853 (N : ℕ) (t : ℝ) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) : w.A.M.F :=
  w381257 (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • w851296 w.A.tow058570 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))

def w606825 {σ : Type} [DecidableEq σ] {N : ℕ} {q q' w856897 : σ → ℕ} (ch : Finset σ)
    (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1))
    (X' : ∀ k : σ × Fin N, w131897 → ZMod (q' k.1)) : ∀ k : σ × Fin N, w131897 → ZMod (q k.1) :=
  fun k ω => if k.1 ∈ ch then X₁ k ω + ((E k ω).val : ZMod (q k.1)) + ((w856897 k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))
    else X₁ k ω

def _root_.w883580.w178017.w091211 {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q w856897 : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (w856897 α)] (ch : Finset σ) (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1)) : w.A.M.F :=
  w381257 (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ ch) fun k =>
    w851296 w.A.tow058570 (v908891 (X₁ k) (E k))

end w920300
