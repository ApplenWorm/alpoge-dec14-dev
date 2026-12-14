module

public import P.M79838
public import P.M77016
public import P.M43883

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w850409 w926984)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory Polynomial

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466

section w090445

variable {p : ℕ} [Fact p.Prime] [NeZero p] (W : w630197 p)

def w917305 {Γ : Type} (Z : w131897 → Γ) (y : W.M.F) : Prop := w850409 W y ∧ v050344 Z y

structure w090445 (n : ℕ) (η : ℝ) (Λ : Finset ℝ) where
  comb : ∀ {σ : Type} [Fintype σ], (σ → w131897 → ZMod (p ^ n)) → (σ × Λ × Fin n → ℝ≥0) →
    W.M.F
  w952185 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a b,
    w369767 (fun ω α => E α ω) → comb E (a + b) = comb E a ⊞₂ comb E b
  w872667 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (t : ℝ≥0)
    a, w369767 (fun ω α => E α ω) → comb E (t • a) = t • comb E a
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a b,
    w369767 (fun ω α => E α ω) →
    w530770 (comb E a) (comb E b) =
      ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * v489123 η
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → w131897 → ZMod (p ^ n))
    (i : τ ↪ σ) a, w369767 (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    comb E a = comb (E ∘ i) fun q => a (i q.1, q.2)
  w163620 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (g : w328301),
    w369767 (fun ω α => E α ω) → g • comb E a = comb (fun α => E α ∘ g.1.symm) a
  w018907 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E E' : σ → w131897 → ZMod (p ^ n)) a,
    w369767 (fun ω α => E α ω) → w369767 (fun ω α => E' α ω) →
    (∀ α l (j : Fin n), a (α, l, j) ≠ 0 →
      ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E α ω - E' α ω) →
    comb E a = comb E' a
  w381272 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (α γ : σ)
    (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2), α ≠ γ → w369767 (fun ω α => E α ω) →
    (∀ l (m : ℕ), ∑ j : Fin n, (if m + i ≤ (j : ℕ) then a (α, l, j) else 0) ≤
      ∑ j : Fin n, if m ≤ (j : ℕ) then a (γ, l, j) else 0) →
    comb (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω)
      a = comb E a
  w215577 : ∀ {Δ : Type} (E : w131897 → ZMod (p ^ n)) (Z : w131897 → Δ) (κ : Δ → ZMod (p ^ n)) a
    (ϱ : ℝ≥0), w369767 E → Indep E Z → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    comb (fun _ : Unit => fun ω => E ω + κ (Z ω)) a ⊞₂ ϱ • w851296 W Z =
      comb (fun _ : Unit => E) a ⊞₂ ϱ • w851296 W Z
  mass : ∀ (E : w131897 → ZMod (p ^ n)) a, w369767 E →
    w530770 (comb (fun _ : Unit => E) a) (w851296 W E) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * v489123 η
  w444638 : ∀ {Δ : Type} (E : w131897 → ZMod (p ^ n)) (Z : w131897 → Δ) a, w369767 E → Indep E Z →
    w530770 (comb (fun _ : Unit => E) a) (w851296 W fun ω => (E ω, Z ω)) =
      ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * v489123 η
  w035550 : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a,
    w369767 (fun ω α => E α ω) → w850409 W (comb E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) (Z : w131897 → Δ)
    a b (y y' : W.M.F), w369767 (fun ω α => E α ω) → Indep (fun ω α => E α ω) Z →
    w917305 W Z y → w917305 W Z y' →
    dist (comb E a ⊞₂ y) (comb E b ⊞₂ y') ^ 2 = dist (comb E a) (comb E b) ^ 2 + dist y y' ^ 2
  pos : ∀ {Δ : Type} (E : w131897 → ZMod (p ^ n)) (Z : w131897 → Δ) a (y : W.M.F), w369767 E → Loc Z →
    w917305 W Z y → 0 ≤ w530770 (comb (fun _ : Unit => E) a) y
  moment : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a (k : ℕ),
    w369767 (fun ω α => E α ω) → Integrable (fun t : ℝ => t ^ (2 * k)) (comb E a).v008408 ∧
      ∫ t, t ^ (2 * k) ∂(comb E a).v008408 ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * w225675 (comb E a) ^ (2 * k)
  w150450 : ∀ (E E' : w131897 → ZMod (p ^ n)) a (ϱ : ℝ≥0), w369767 E → w369767 E' →
    (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    dist (comb (fun _ : Unit => E) a) (comb (fun _ : Unit => E') a) ≤
      4 * ϱ * √(H fun ω => E ω - E' ω)
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a,
    w369767 (fun ω α => E α ω) → (comb E a).v463997 = 0
  unit : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod (p ^ n)) a
    (β : σ → (ZMod (p ^ n))ˣ), w369767 (fun ω α => E α ω) → comb (fun α ω => β α * E α ω) a = comb E a

variable {W}

open Classical in
def w090445.w389865 {n η Λ} (𝒥 : w090445 W n η Λ) (l : Λ) (j : Fin n) (E₁ E₂ : w131897 → ZMod (p ^ n))
    (s : OnePoint (ZMod p)) : W.M.F :=
  𝒥.comb (match s with
      | OnePoint.infty => ![E₂, E₁]
      | (s : ZMod p) => ![fun ω => E₁ ω + s.val * E₂ ω, E₂])
    fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0

open Classical in
def w090445.w576916 {n η Λ} (𝒥 : w090445 W n η Λ) : Prop :=
  ∀ (l : Λ) (j : Fin n) (E₁ E₂ : w131897 → ZMod (p ^ n)) (N : Finset (OnePoint (ZMod p)))
    (s : OnePoint (ZMod p)), w369767 (fun ω => (E₁ ω, E₂ ω)) → 3 ≤ N.card →
    let h := w926984 p (N.map (v343061 p))
      (fun v => (lo η l).toNNReal • 𝒥.w389865 l j E₁ E₂ (Function.invFun (v343061 p) v)) (v343061 p s)
    w225675 h ^ 2 = N.card ^ 2 * lo η l ^ 2 * (2 * j + 1) * v489123 η -
            2 * N.card * lo η l * (v579514 η l - lo η l) + (v579514 η l ^ 2 - lo η l ^ 2) ∧
    dist h (((N.card : ℝ≥0) * (lo η l).toNNReal) • 𝒥.w389865 l j E₁ E₂ s) ^ 2 =
      v579514 η l ^ 2 - lo η l ^ 2

end w090445

end w357961.w534253.w357961.w080701
