module

public import P.M68977
public import P.M23576
public import P.M35418

namespace w357961.w534253.w357961.w075803
export _root_.w357961.w075803 (w354531 v376252 w499190 v296260)
end w357961.w534253.w357961.w075803
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w534253.w357961.w075803
open _root_.w357961 _root_.w357961.w075803
open w903466

section w334822
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ}
open Classical in
def v754111 [Infinite K] (hM : M.v296260 = 1) (N : Fin k → OnePoint K) (z : Fin k → M.F) (s : K × K) : M.F :=
  if h : ∃ D : w904492.v999155 M k, (∀ v, D.g v = w904492.w004295 (N v)) ∧ D.z = z then (h.choose.h hM).v892529 s else 0
open Classical in
def v568159 [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Fin k → OnePoint K) (z : Fin k → M.F)
    (s : OnePoint K) : M.F :=
  w080701.w926984 p (Finset.univ.image N) (Function.extend N z 0) s
def w447294 (K : Type) [Field K] : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty]
def v708981 (ρ : ℕ) (x : M.F) : M.F := (x.v189190 1 0 one_pos).v311397 ρ
def w501155 (W : w058570 K) (l : ℝ≥0) {Γ : Type} (Z : w131897 → Γ) : W.M.F := l • W.F (w142571.F (Setoid.ker Z))
end w334822

variable {p : ℕ} [Fact p.Prime] [NeZero p]
def w910115 (s : ZMod p) : OnePoint (AlgebraicClosure (ZMod p)) := (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) s :)
def w342176 {n : ℕ} (x : ZMod (p ^ n)) : ZMod p := (x.val : ZMod p)

def w745122 (W : w080701.w630197 p) (n : ℕ) : Type 1 :=
  ∀ {σ : Type} [Fintype σ], (σ → w131897 → ZMod (p ^ n)) → (σ × Fin n → ℝ≥0) → W.M.F

structure w216828 {W : w080701.w630197 p} {n : ℕ} (ζ : w745122 W n) (κ κ₁ : ℝ) (l : ℝ≥0) : Prop where
  add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a b,
    w369767 (fun ω α => E α ω) → ζ E (a + b) = ζ E a ⊞₂ ζ E b
  smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (t : ℝ≥0) a,
    w369767 (fun ω α => E α ω) → ζ E (t • a) = t • ζ E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a b, w369767 (fun ω α => E α ω) →
    w903466.w530770 (ζ E a) (ζ E b) = ∑ x, ∑ y, (a x : ℝ) * v376252 σ n κ x y * b y
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → w131897 → ZMod (p ^ n)) (i : τ ↪ σ) a,
    w369767 (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → ζ E a = ζ (E ∘ i) fun q => a (i q.1, q.2)
  w163620 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (g : w354531),
    w369767 (fun ω α => E α ω) → g • ζ E a = ζ (fun α => w205776 g (E α)) a
  w381272 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (α γ : σ) (β χ : ZMod (p ^ n)),
    α ≠ γ → IsUnit β → w369767 (fun ω α => E α ω) → (∀ m, w499190 (fun j => a (α, j)) m ≤ w499190 (fun j => a (γ, j)) m) →
    ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a = ζ E a
  w215577 : ∀ {Δ : Type} (E : w131897 → ZMod (p ^ n)) (Z : w131897 → Δ) (f : Δ → ZMod (p ^ n)) a, w369767 E → Indep E Z →
    ∑ j, a ((), j) ≤ 1 →
    ζ (fun _ : Unit => fun ω => E ω + f (Z ω)) a ⊞₂ w501155 W l Z = ζ (fun _ : Unit => E) a ⊞₂ w501155 W l Z
  mod : ∀ (E E' : w131897 → ZMod (p ^ n)) a, w369767 E → w369767 E' →
    dist (ζ (fun _ : Unit => E) a) (ζ (fun _ : Unit => E') a) ≤
      4 * (l * ∑ j, a ((), j)) * √(w080701.H fun ω => E ω - E' ω)
  w150208 : ∀ {Δ : Type} (E : w131897 → ZMod (p ^ n)) (Z : w131897 → Δ) a, w369767 E → Indep E Z →
    w903466.w530770 (ζ (fun _ : Unit => E) a) (w501155 W 1 fun ω => (E ω, Z ω)) = v296260 n κ₁ fun j => a ((), j)
  w035550 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a,
    w369767 (fun ω α => E α ω) → w080701.w850409 W (ζ E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (Z : w131897 → Δ) a b
    (y y' : W.M.F), w369767 (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z → w080701.w917305 W Z y → w080701.w917305 W Z y' →
    dist (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') ^ 2 = dist (ζ E a) (ζ E b) ^ 2 + dist y y' ^ 2
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a,
    w369767 (fun ω α => E α ω) → (ζ E a).v463997 = 0
  tail : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (A : ℝ≥0),
    w369767 (fun ω α => E α ω) → (A * dist (ζ E a) ((ζ E a).v311397 A)) ^ 2 ≤ 3 * w903466.w225675 (ζ E a) ^ 4

def w151421 {W : w080701.w630197 p} {n : ℕ} (ζ : w745122 W n) (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ) (e : ℝ) : Prop :=
  ∀ (E : σ → w131897 → ZMod (p ^ n)) (N : Fin k → ZMod (p ^ n)) (β χ : ZMod (p ^ n)) (s : ZMod p),
    w369767 (fun ω α => E α ω) → Function.Injective (fun v => w342176 (N v)) → IsUnit β → s * w342176 β = w342176 χ →
    k * w903466.w225675 (ζ E a) ^ 2 - (v296260 n κ (fun j => a (α, j)) - v296260 n κ fun j => a (γ, j)) - e ≤
      w903466.w530770 (v568159 p (fun v => w910115 (w342176 (N v)))
          (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) (w910115 s))
        (ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a)

def w158275 {W : w080701.w630197 p} {n η Λ} (𝒥 : w080701.w090445 W n η Λ) : w745122 W n :=
  fun E a => 𝒥.comb E fun q => a (q.1, q.2.2) * (w080701.lo η q.2.1).toNNReal

end w357961.w534253.w357961.w075803
