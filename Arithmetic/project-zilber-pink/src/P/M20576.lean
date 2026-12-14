import Mathlib
import P.M70059

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w902030

noncomputable section

def w130748 {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin a → ℂ := fun i => P (Fin.castAdd n i)

def w917920 {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin n → ℂ := fun j => P (Fin.natAdd a j)

def Sub (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ j : Fin n, MvPolynomial.X (Fin.natAdd a j) ∉ q

def w946573 (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Set (Fin (a + n) → ℂ) :=
  {P | P ∈ w099071.w687955 q ∧ ∀ j : Fin n, w917920 P j ≠ 0}

def w316019 (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : ℤ :=
  ((sInf {r : ℕ | w211692.w497635 (w130748 '' w946573 a n q) r} : ℕ) : ℤ) +
    ((n : ℤ) - (w598703.w437001 (w917920 '' w946573 a n q) : ℤ)) - (w211692.w455328 q : ℤ)

def w413159 : Prop :=
  w598703.w012384 → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (a + n)) ℂ)),
      (∀ q ∈ Qs, Sub a n q ∧ p ≤ q ∧ w316019 a n q < e) ∧
        ∀ q, Sub a n q → p ≤ q → w316019 a n q < e → ∃ q' ∈ Qs, q' ≤ q

def w797695 : Prop :=
  w598703.w012384 → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    {q | Sub a n q ∧ p ≤ q ∧ ∀ q', Sub a n q' → p ≤ q' → q' < q → w316019 a n q < w316019 a n q'}.Finite

theorem w208868 (a n : ℕ) : Sub a n ⊥ :=
  ⟨Ideal.isPrime_bot, fun _ h => MvPolynomial.X_ne_zero _ (Ideal.mem_bot.1 h)⟩

end

end w902030
