module
public import P.M81460
public import P.M83298
public import P.M82343

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.One w439130.V.w618655 w439130.V.w564828
open Fintype (card)

section
variable {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]

def w403795 (w : Option Nat.Primes) (ε : ℝ) (x u : ι → ℚ) : Prop :=
  w.elim (∀ l, w440787 none (u l / x l) ≤ ε) fun q => w868657 q x u

def w950587 (x : ι → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (G : ℝ) : Prop :=
  ∃ o : Option Nat.Primes → ℝ, (Function.support o).Finite ∧ G ≤ ∑ᶠ w, o w ∧ ∀ w (C' : Matrix β κ ℚ) (C : Matrix β β ℚ),
    (∀ a, w403795 w 1 x ((C' * V + C * U) a)) → w440787 w C.det ≤ Real.exp (-o w)

def w943029 (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) (θ : κ → ℚ) : Prop :=
  ∀ w c, w403795 w 1 x (c ᵥ* V) → w440787 w (c ⬝ᵥ θ) ≤ w.elim ε fun _ => 1

def w004977 (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop := ∃ θ, θ ≠ 0 ∧ w943029 x V ε θ

def w654520 (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop :=
  ∃ e : Matrix κ κ ℚ, e.det ≠ 0 ∧ ∀ w i, w403795 w ε x ((e * V) i)

def w544777 {F : Type} [Field F] (x : ι → F) (V : Matrix κ ι F) (I : κ → ι) : Matrix κ κ F :=
  Matrix.of fun a b => V a (I b) / x (I b)
end

def w217348 (ι : Type) : Matrix Empty ι ℚ := 0

def w638648 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → ℚ), (∀ l, x l ≠ 0) →
  (∃ M : Option Nat.Primes → Matrix ι ι ℚ, (Set.range M).Finite ∧ ∀ w, (M w).det ≠ 0 ∧
    ∀ u, w403795 w 1 x u ↔ ∀ l, w440787 w ((u ᵥ* M w) l) ≤ 1) ∧
  ∀ w ε u, (w403795 w ε x u → ∀ l, (w440787 w (x l) ≤ 1 → w440787 w (u l) ≤ w.elim ε fun _ => 1) ∧
      w440787 w (u l / x l) ≤ w.elim ε fun q => ((q : ℕ) : ℝ)) ∧
    ((∀ l, w440787 w (u l / x l) ≤ 1) → w403795 w 1 x u)

def w357287 : Prop := ∀ (F ι κ : Type) [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ)
  (x : ι → F) (V : Matrix κ ι F), (∀ l, x l ≠ 0) → LinearIndependent F V.row →
    ∃ I, (w544777 x V I).det ≠ 0 ∧ ∀ a l, w (((w544777 x V I)⁻¹ * V) a l / x l) ≤ 1

def w702182 : Prop := (∀ (ι ι' κ κ' β β' : Type) [Fintype κ] [Fintype κ'] [Fintype β] [Fintype β'] [DecidableEq β]
    [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ)
    (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ) (R : Matrix β' β' ℚ) (e : β' ≃ β) (G G' : ℝ), G' ≤ G →
    V'.submatrix id j = P * V → U'.submatrix id j = Q * V + R * U.submatrix e id → R.det ≠ 0 →
      w950587 (x' ∘ j) V U G → w950587 x' V' U' G') ∧
  ∀ (ι κ : Type) [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ),
    (w950587 x V (w217348 ι) G ↔ G ≤ 0) ∧ (w950587 x (w217348 ι) V G → w360535 x V G)

def w232116 : Prop := ∀ (ι κ μ β : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
  (x : ι → ℚ) (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ) (G G' : ℝ), (∀ l, x l ≠ 0) →
  LinearIndependent ℚ (fromRows (fromRows V W) U).row → w950587 x (fromRows V W) U G → w950587 x V W G' →
    w950587 x V (fromRows W U) (G + G' - 4 * (card κ + card μ + card β + 1 : ℕ) ^ 2)

def w347470 : Prop := ∀ (ι κ β : Type) [Fintype κ] [Fintype β] [DecidableEq β] (x : ι → ℚ) (V : Matrix κ ι ℚ)
  (U : Matrix β ι ℚ) (B : Matrix β β ℚ) (b : Option Nat.Primes → ℝ), B.det ≠ 0 → (Function.support b).Finite →
  (∀ w c c' y y', w403795 w 1 x (c ᵥ* V + y ᵥ* U) → w403795 w 1 x (c' ᵥ* V + y' ᵥ* U) →
    w440787 w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (b w)) → w950587 x V U (-(card β / 2 * ∑ᶠ w, b w) - card β ^ 2)

def w870039 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ),
  (∀ l, x l ≠ 0) → LinearIndependent ℚ V.row → 0 < ε → w004977 x V ε ∨ w654520 x V (12 ^ card κ / ε)

def w919668 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ)
  (G Λ : ℝ), (∀ l, x l ≠ 0) → 0 ≤ Λ → w943029 x V (Real.exp Λ) θ → ¬ w950587 x (w217348 ι) V G → ∀ I,
  (w544777 x V I).det ≠ 0 → logHeight ((w544777 x V I)⁻¹ *ᵥ θ) ≤ G + 2 * ∑ l, logHeight₁ (x l) + Λ + card κ ^ 2

def w586832 : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℚ) (R : ℕ), ∃ S : Finset Nat.Primes,
  (∀ q ∉ S, ∀ l, |padicValRat q (x l)| ≤ R) ∧ R * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * ∑ l, logHeight₁ (x l)

def w253994 : Prop := v131027.w110534 → w702182
def w183569 : Prop := v131027.w110534 → w638648 → w232116
def w627491 : Prop := v131027.w110534 → w347470
def w948294 : Prop := v131027.w110534 → w503090 → w638648 → w357287 → w870039
def w283703 : Prop := v131027.w110534 → w638648 → w919668

end w439130.V.w121505
