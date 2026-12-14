import P.M38138
import P.M46456

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.G
open w357961 w357961.w075803
open w357961.w560388 (w689164 w213904 w816080)

def w322656 (X : w213904) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) {V : Type}
    (𝒲 : List (w689164 (w667447 ι V) × w689164 (w667447 ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) → (∀ q ∈ 𝒲, q.1.v783589 (w667447.v364617 k) ∧ q.2.v783589 (w667447.v364617 k)) → 0 < η →
    ∃ (s : w816080) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p)
      (ζ : w075803.w745122 W n) (σ : ℝ) (E : w536022 dep → w080701.w131897 → ZMod (p ^ n)) (y : V → ι → ℤ),
      X p W n ζ (σ ^ 2) → w080701.w369767 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      v₀ ≤ w845683 s ζ E σ ∧ ∀ q ∈ 𝒲,
        |w919496.rel (w634623 s ζ E σ y q.1) (w634623 s ζ E σ y q.2) - w845683 s ζ E σ * w726233 p dep (s.N * σ) y q.1 q.2|
          ≤ η * w845683 s ζ E σ

def w243134 (X : w213904) : Prop :=
  ∀ (R : w913560) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), Nonempty ι →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) → Nonempty (w671627 dep X R τ)
def w207276 (X : w213904) : Prop := (∀ R : w913560, 0 < R.n → Nonempty (w560388.v818032 X R)) → w243134 X

def w708469 (X : w213904) : Prop :=
  ∀ (R : w913560) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : w671627 dep X R τ) (k : ℕ)
    {V : Type} (Y : V → ι → v998482) (𝒲 : List (w689164 (w667447 ι V) × w689164 (w667447 ι V))) (η : ℝ),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l) → (∀ v, v732368 R τ (Y v)) →
    (∀ q ∈ 𝒲, q.1.v783589 (w667447.v364617 k) ∧ q.2.v783589 (w667447.v364617 k)) → 0 < η →
    ∃ s : w816080, ∀ᶠ p in R.w113581, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |w919496.rel (W.eval s Y q.1) (W.eval s Y q.2) - ℓ * w726233 (p.2 : ℕ) dep (s.N * W.σ p) (fun v l => Y v l p.1) q.1 q.2|
        ≤ η * ℓ
def w097485 (X : w213904) : Prop := w322656 X → w708469 X

def w610146 {ι V : Type} (Y : V → ι → v998482) (z : V) (ϖ : ι) : ℕ → ℕ := fun i => (Y z ϖ i).toNat

def w300987 (X : w213904) : Prop :=
  ∀ (R : w913560) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0) (W : w671627 dep X R τ) (s : w816080)
    (k : ℕ) {V : Type} (Y : V → ι → v998482) (o : V) (small : Set V) (r : v922959 ι V),
    Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    (∀ v, v732368 R τ (Y v)) → Y o = 0 → (∀ v ∈ small, w428059 R (Y v)) →
    r.S.v783589 (w667447.v364617 k) → (r.K o).v783589 (fun a => a.v364617 k ∧ a.w231743 small) →
    (∀ l, r.ω l = τ l ∨ r.ω l = 0 ∧ Y r.z l = 0) →
    (∀ f ∈ r.pl, dep f.ϖ = 1 ∧ 0 ≤ f.g ∧ (∀ i, 0 < Y r.z f.ϖ i) ∧ (v921748.fin (w610146 Y r.z f.ϖ)).v364617 R ∧
      0 < (v921748.fin (w610146 Y r.z f.ϖ)).depth R ∧ 2 * (v921748.fin (w610146 Y r.z f.ϖ)).depth R < τ f.ϖ) →
    r.pl.Pairwise (fun f f' => (v921748.fin (w610146 Y r.z f.ϖ)).w712102 R (.fin (w610146 Y r.z f'.ϖ))) →
    ((r.pl.map fun f => (v921748.fin (w610146 Y r.z f.ϖ)).depth R * f.g).sum - r.γ) *
        w919496.rel (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (r.pl.map fun f => (v921748.fin (w610146 Y r.z f.ϖ)).depth R * f.g *
        (w919496.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          w919496.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum

def w511621 (T : w673368) (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
    T.w828347 p N y fun v l => v023688 (y v l) / J
def w312700 (T : w673368) : Prop :=
  ∀ (J : ℕ → ℝ) (y : ℕ → T.V → T.ι → ℤ) (M : ℕ → ℤ),
    (∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) ∧ M i ≠ 0 ∧ v023688 (M i) ≤ T.k * J i) → ∃ i, w511621 T (J i) (y i) (M i)

def w915627 (X : w213904) : Prop := w243134 X → w708469 X → w300987 X → ∀ T : w673368, T.v855993 → w312700 T

end w439130.G
