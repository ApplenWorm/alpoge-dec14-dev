import Mathlib

namespace E291425
open MvPolynomial
noncomputable section

abbrev w687479 : Type := AlgebraicClosure ℚ

structure w201436 (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) w687479
  homogeneous : ∀ i, (F i).IsHomogeneous d
  w721993 : ∀ y : Fin (N + 1) → w687479, (∀ i, eval y (F i) = 0) → y = 0

variable {N d : ℕ}

def w201436.v718188 (f : w201436 N d) (x : Fin (N + 1) → w687479) (n : ℕ) : Fin (N + 1) → w687479 :=
  (fun y i => eval y (f.F i))^[n] x

def w201436.v511422 (f : w201436 N d) : MvPolynomial (Fin (N + 1)) w687479 := (Matrix.of fun i j => pderiv j (f.F i)).det

def w201436.w238640 (f : w201436 N d) (x : Fin (N + 1) → w687479) (W : Set (MvPolynomial (Fin (N + 1)) w687479)) : Set ℕ :=
  {n | ∀ A ∈ W, eval (f.v718188 x n) A = 0}

def w702894 (W : Set (MvPolynomial (Fin (N + 1)) w687479)) : Prop := ∀ A ∈ W, ∃ m, A.IsHomogeneous m

def w211264 (W : Set (MvPolynomial (Fin (N + 1)) w687479)) : Prop :=
  ∀ (L : Type) [Field L] [Algebra w687479 L] (y : Fin (N + 1) → L) (b : Fin (N + 1)), y b = 1 →
    (∀ A ∈ W, aeval y A = 0) → Algebra.trdeg w687479 (IntermediateField.adjoin w687479 (Set.range y)) ≤ 1

def w293372 (S : Set ℕ) : Prop := ∃ T : Finset (ℕ × ℕ), S = {n | ∃ p ∈ T, ∃ j, n = p.1 + p.2 * j}

def w209440 : Prop := ∀ (d : ℕ) (f : w201436 2 d), 2 ≤ d → ∀ x : Fin 3 → w687479, x ≠ 0 →
  ∀ W : Set (MvPolynomial (Fin 3) w687479), w702894 W → w293372 (f.w238640 x W)

def w897473 : Prop := ∀ (N d : ℕ) (f : w201436 N d), 2 ≤ d → ∀ x : Fin (N + 1) → w687479, x ≠ 0 →
  (f.w238640 x {f.v511422}).Finite → ∀ W : Set (MvPolynomial (Fin (N + 1)) w687479), w702894 W → w211264 W →
    w293372 (f.w238640 x W)

end
end E291425
