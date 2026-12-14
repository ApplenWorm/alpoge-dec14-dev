import P.M07894

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ}

def w370543 {A : Type} (r : A → v608917 p) : Matrix Unit A (v608917 p) := Matrix.of fun _ => r

def w363385 (j : Fin n) : Fin n := ⟨n - 1, by have := j.isLt; omega⟩

def w772670 (ξ : w672285 W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (V : w131897 → ZMod (p ^ n)) (v : A → v608917 p)
    (j : Fin n), w369767 (fun ω α => Sum.elim Z (fun _ : Unit => V) α ω) → w012146 (w370543 v) →
    (ξ (Sum.elim Z fun _ : Unit => V) (w370543 (Sum.elim v 0)) (Pi.single ((), j) 1) ⊞₂
        ξ (Sum.elim Z fun _ : Unit => V) (w370543 (Sum.elim 0 1))
          (fun q => if (q.2 : ℕ) + j + 2 = n then 1 else 0)) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (w370543 (Sum.elim 0 1)) (Pi.single ((), w363385 j) 1) =
    ξ (Sum.elim Z fun _ : Unit => V) (w370543 (Sum.elim ((p : v608917 p) ^ (n - 1 - j) • v) 1))
        (Pi.single ((), w363385 j) 1) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (w370543 (Sum.elim 0 1)) (Pi.single ((), w363385 j) 1)

def w627263 (ξ : w672285 W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (N : ℕ) (V : Fin (N + 1) → w131897 → ZMod (p ^ n))
    (b : Fin n → ℝ≥0), w369767 (fun ω α => Sum.elim Z V α ω) →
    w225675 (((N + 1 : ℕ) : ℝ≥0)⁻¹ • w502595 (fun s => if h : s < N + 1 then
            ξ (Sum.elim Z V) (w370543 (Pi.single (Sum.inr ⟨s, h⟩) 1)) (fun q => b q.2) else 0) (N + 1)) ^ 2 =
      w225675 (ξ (Sum.elim Z V) (w370543 (Pi.single (Sum.inr 0) 1)) (fun q => b q.2)) ^ 2 / (N + 1)

def w965869 : Prop := w521680 → w134372 fun ζ ξ κ => w987148 ξ → w970193 ζ ξ κ → w772670 ξ

def w447415 : Prop := w134372 fun ζ ξ κ => w970193 ζ ξ κ → w627263 ξ

end w439130.w906888.w565755.v249888
