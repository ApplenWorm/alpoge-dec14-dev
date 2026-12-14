module

public import P.M37555

public import P.M12905

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w734374)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

def w075987 (W : w630197 p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → w131897 → ZMod (p ^ n)) : W.M.F :=
  w381257 Finset.univ fun α => w532075 W n (E α)

def v957874 {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → w131897 → R) : w131897 → R :=
  fun ω => ∑ α, a α * E α ω

def w020511 {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n))
    (E : σ → w131897 → ZMod (p ^ n)) : w131897 → ZMod p :=
  v957874 (fun α => w117678 p 0 (a α)) fun α => w117678 p i ∘ E α

def w501155 {n : ℕ} (q y : w583508 W n) (E₁ E₂ : w131897 → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (w339665 E₁ E₂ s) ⊞₂ y (w734374 E₁ E₂ s)

def w685730 (D : v873289 W) (η l : ℝ) (j : ℕ) (E₁ E₂ : w131897 → ZMod (p ^ (j + 1))) : W.M.F :=
  (w744239 D η l j).up (j + 1) E₁ ⊞₂ (w744239 D η l j).up (j + 1) E₂

def w551518 (D : v873289 W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : w131897 → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  v812354 p C (fun v => D.w173384 (γ * (1 - w609296 η l)) (w339665 (w117678 p 0 ∘ E₁) (w117678 p 0 ∘ E₂) v)) s ⊞₂
    v812354 p C (fun v => D.w173384 (γ * w609296 η l) (w339665 (w117678 p j ∘ E₁) (w117678 p j ∘ E₂) v)) s

end w357961.w534253.w357961.w080701
