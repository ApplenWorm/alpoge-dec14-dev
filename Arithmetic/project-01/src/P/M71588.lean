import P.M44363

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 MvPolynomial

abbrev w056039 (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
abbrev w844196 (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def w568198 : w056039 ι φ s := Sum.inr (Sum.inl ())
def w147868 (j : Fin s) (f : φ) (a : Fin 4) : w056039 ι φ s := Sum.inr (Sum.inr ((j, f), a))

def w582906 (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2
def w455204 (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)
def w093005 (k : ℕ) : ℕ := 1000 * k ^ 8
def w885182 (k : ℕ) : ℕ := 4 * k
def w927159 (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(w582906 n k : ℝ) * τ l⌉₊
def w110935 (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a
def hom (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (w056039 ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (w568198 : w056039 ι φ s) (E - Finsupp.weight w a))
    (U.coeff a)
def w029735 (n k : ℕ) : ℝ := (1 / (w582906 n k : ℝ) + w455204 k) / w885182 k
def w232697 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : w056039 ι φ s → ℝ
  | Sum.inl l => w927159 n k τ l * w029735 n k
  | Sum.inr (Sum.inl _) => w029735 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (w885182 k : ℝ)), w110935 (w927159 n k τ) (u j f) * w029735 n k,
      (1 / 4 + w455204 k) / w885182 k, (1 / (w582906 n k : ℝ) + 2 * w455204 k) / w885182 k] : Fin 4 → ℝ) a
def w451514 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / w885182 k
def w024830 (s : ℕ) (j : ℕ) (f : φ) : w056039 ι φ s := if h : j < s then w147868 ⟨j, h⟩ f 0 else w568198
def M' [Fintype φ] (s : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (M : ℤ) : ℤ := M * ∏ j : Fin s, ∏ f, eval z (u j f)

def w529005 (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((w582906 n k : ℝ) * Real.log q)⌉₊
def w842588 (q : ℕ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (j : ℕ) (f : φ) : ℕ := Nat.log q (eval z (u j f)).toNat
def y' (n k q : ℕ) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : w056039 ι φ s → ℤ
  | Sum.inl l => z l
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr ((j, f), a)) =>
    (![eval z (u j f), (q : ℤ) ^ w842588 q z u j f,
      ((q : ℤ) ^ w529005 n k q J * (q : ℤ) ^ (w842588 q z u j f + 1)) % eval z (u j f),
      ((q : ℤ) ^ w529005 n k q J * (q : ℤ) ^ (w842588 q z u j f + 1) -
        ((q : ℤ) ^ w529005 n k q J * (q : ℤ) ^ (w842588 q z u j f + 1)) % eval z (u j f)) / eval z (u j f)] : Fin 4 → ℤ) a
def e' (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) : w056039 ι φ s → ℕ
  | Sum.inl l => w529005 n k q J * w927159 n k τ l
  | Sum.inr (Sum.inl _) => w529005 n k q J
  | Sum.inr (Sum.inr ((j, f), a)) => (![w842588 q z u j f, w529005 n k q J * w110935 (w927159 n k τ) (u j f), w842588 q z u j f + 1,
      w529005 n k q J + 1] : Fin 4 → ℕ) a
def w913770 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    w844196 κ φ s → MvPolynomial (w056039 ι φ s) ℤ
  | Sum.inl i => hom (w927159 n k τ) (w110935 (w927159 n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (w927159 n k τ) (w110935 (w927159 n k τ) (u j f)) (u j f) - X (w147868 j f 0) * X (w147868 j f 1),
      X (w147868 j f 2) * X w568198 + X (w147868 j f 3) * X (w147868 j f 0) - 1] : Fin 2 → MvPolynomial (w056039 ι φ s) ℤ) a
end

end w439130.E.w735106
