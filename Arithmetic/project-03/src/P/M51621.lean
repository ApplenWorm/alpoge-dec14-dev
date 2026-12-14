module
public import P.M54094
public import P.M26075

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open w351061 NumberField Height MvPolynomial Module w439130.V.w618655
open Fintype (card)

def v211985 {σ ν : Type} (R : ν → MvPolynomial (Option σ) ℤ) (l : ν) : MvPolynomial (σ ⊕ ν) ℤ :=
  rename (fun o : Option σ => o.elim (.inr l) .inl) (R l)

def w312125 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (n β : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (R : ν → MvPolynomial (Option σ) ℤ),
    card σ ≤ n → card ν ≤ 2 ^ β → (∀ l, v992012 (2 ^ β) (R l)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), v732650 (v211985 R) x v →
      w536890 (e n β (finrank ℚ F)) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, w015344 x v (a w) ≠ 0) → (∀ w, w015344 x v (b w) ≠ 0) →
        w449595 (w015344 x v) (fun I s => x (I s)) a b ≤
          (1 / 2 ^ β : ℝ) * ∑ i, logHeight₁ (x (.inl i)) + err n β (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def w027926 (E : ℕ → ℕ → ℕ) : Prop :=
  w312125 (fun n β d => E (n + d) β) fun n β d L => L + E (n + d) β

def w160121 (a β : ℕ) : ℕ := w719260 4 (2 ^ (10 ^ 4 * (a + 1) ^ 3) * (β + 1))

def w168986 : Prop := w027926 w160121

def w642877 (g : ℕ) : ℕ := w719260 5 (10 ^ 8 * (g + 1) ^ 3)

def w864398 : Prop := w214750.w291154 w642877 w642877 ∧ w214750.w965511 w642877 w642877

end w439130.V.w121505
