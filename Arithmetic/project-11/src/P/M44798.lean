import P.M44363

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w089526
open MvPolynomial

abbrev w443265 (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)

abbrev w866719 (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def w189267 : w443265 ι φ s := Sum.inr (Sum.inl ())

def w829441 (j : Fin s) (f : φ) (a : Fin 4) : w443265 ι φ s :=
  Sum.inr (Sum.inr ((j, f), a))

def w283026 (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2

def w776732 (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)

def w871630 (k : ℕ) : ℕ := 1000 * k ^ 8

def w330807 (k : ℕ) : ℕ := 4 * k

def w445442 (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(w283026 n k : ℝ) * τ l⌉₊

def w940087 (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a

def v089293 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (w443265 ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a +
    Finsupp.single (w189267 : w443265 ι φ s) (E - Finsupp.weight w a)) (U.coeff a)

def w534108 (n k : ℕ) : ℝ := (1 / (w283026 n k : ℝ) + w776732 k) / w330807 k

def w468229 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : w443265 ι φ s → ℝ
  | Sum.inl l => w445442 n k τ l * w534108 n k
  | Sum.inr (Sum.inl _) => w534108 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (w330807 k : ℝ)),
      w940087 (w445442 n k τ) (u j f) * w534108 n k,
      (1 / 4 + w776732 k) / w330807 k,
      (1 / (w283026 n k : ℝ) + 2 * w776732 k) / w330807 k] : Fin 4 → ℝ) a

def w172225 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / w330807 k

def w495231 (s : ℕ) (j : ℕ) (f : φ) : w443265 ι φ s :=
  if h : j < s then w829441 ⟨j, h⟩ f 0 else w189267

def w964840 [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ :=
  M * ∏ j : Fin s, ∏ f, eval z (u j f)

def w005506 (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((w283026 n k : ℝ) * Real.log q)⌉₊

def w770292 (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ :=
  Nat.log q (eval z (u j f)).toNat

def w797591 (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    w443265 ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ w770292 q z u j f,
      ((q : ℤ) ^ w005506 n k q J * (q : ℤ) ^ (w770292 q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ w005506 n k q J * (q : ℤ) ^ (w770292 q z u j f + 1) -
        ((q : ℤ) ^ w005506 n k q J * (q : ℤ) ^ (w770292 q z u j f + 1)) %
          eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a

def w706992 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    w443265 ι φ s → ℕ
  | Sum.inl l => w005506 n k q J * w445442 n k τ l
  | Sum.inr (Sum.inl _) => w005506 n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![w770292 q z u j f,
      w005506 n k q J * w940087 (w445442 n k τ) (u j f),
      w770292 q z u j f + 1, w005506 n k q J + 1] : Fin 4 → ℕ) a

def w290052 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) : w866719 κ φ s → MvPolynomial (w443265 ι φ s) ℤ
  | Sum.inl i => v089293 (w445442 n k τ) (w940087 (w445442 n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) =>
    (![v089293 (w445442 n k τ) (w940087 (w445442 n k τ) (u j f)) (u j f) -
        X (w829441 j f 0) * X (w829441 j f 1),
      X (w829441 j f 2) * X w189267 + X (w829441 j f 3) * X (w829441 j f 0) - 1] :
      Fin 2 → MvPolynomial (w443265 ι φ s) ℤ) a

end

end w403962.w089526
