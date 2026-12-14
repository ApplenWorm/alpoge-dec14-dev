import P.M44363

section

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
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (w568198 : w056039 ι φ s)
      (E - Finsupp.weight w a))
    (U.coeff a)
def w029735 (n k : ℕ) : ℝ := (1 / (w582906 n k : ℝ) + w455204 k) / w885182 k
def w232697 (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : w056039 ι φ s → ℝ
  | Sum.inl l => w927159 n k τ l * w029735 n k
  | Sum.inr (Sum.inl _) => w029735 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (w885182 k : ℝ)), w110935 (w927159 n k τ) (u j f) * w029735 n k,
      (1 / 4 + w455204 k) / w885182 k, (1 / (w582906 n k : ℝ) + 2 * w455204 k) / w885182 k] : Fin 4 → ℝ) a
def w451514 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / w885182 k
def w024830 (s : ℕ) (j : ℕ) (f : φ) : w056039 ι φ s := if h : j < s then w147868 ⟨j, h⟩ f 0 else w568198

def w529005 (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((w582906 n k : ℝ) * Real.log q)⌉₊
def w913770 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    w844196 κ φ s → MvPolynomial (w056039 ι φ s) ℤ
  | Sum.inl i => hom (w927159 n k τ) (w110935 (w927159 n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (w927159 n k τ) (w110935 (w927159 n k τ) (u j f)) (u j f) - X (w147868 j f 0) * X
                             (w147868 j f 1),
      X (w147868 j f 2) * X w568198 + X (w147868 j f 3) * X (w147868 j f 0) - 1] : Fin 2 → MvPolynomial (w056039 ι φ s) ℤ) a
end

end w439130.E.w735106

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 MvPolynomial

def w948928 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (w056039 ι φ s) ≤ w093005 k ∧ Fintype.card (w844196 κ φ s) ≤ w093005 k ∧ Fintype.card φ ≤ w093005 k ∧ n ≤
      w093005 k ∧ s ≤ w093005 k ∧
    k < w093005 k ∧ 1 ≤ k

end w439130.E.w735106

end

end

namespace w439130.E.w735106

theorem w686411 : w948928 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk
  have hk : 1 ≤ k := by omega
  have w809874 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  have w963968 : s * Fintype.card φ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hsk hφ
  simp only [w093005, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

end w439130.E.w735106

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 MvPolynomial

namespace w118186

theorem w333439 (n k : ℕ) : (w582906 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [w582906]

theorem w002612 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : w927159 n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold w927159
  rw [Nat.ceil_le, w333439]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

end w118186

end w439130.E.w735106

end

end
