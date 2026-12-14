module
public import P.M95130
public import Mathlib.ModelTheory.Definability

@[expose] public section

namespace w387988

open w351061

inductive w477102 : ℕ → Type
  | succ : w477102 1

inductive w880666 : ℕ → Type
  | coprime : w880666 2

def w746254 : FirstOrder.Language where
  Functions := w477102
  Relations := w880666

instance w392558 : w746254.Structure ℕ where
  funMap := fun {n} f v => match n, f, v with
    | _, w477102.succ, v => v 0 + 1
  RelMap := fun {n} r v => match n, r, v with
    | _, w880666.coprime, v => Nat.Coprime (v 0) (v 1)

def w947011 : Prop :=
  (∅ : Set ℕ).Definable w746254 {v : Fin 3 → ℕ | v 0 + v 1 = v 2} ∧
    (∅ : Set ℕ).Definable w746254 {v : Fin 3 → ℕ | v 0 * v 1 = v 2}

def w032655 : Prop :=
  (∃ k : ℕ, ∀ x y : ℕ, 0 < x → 0 < y → (∀ i ≤ k, w856042 (x + i) = w856042 (y + i)) → x = y) →
    w947011

def w907644 : Prop :=
  {n : ℕ | ∃ l : List ℕ, (∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) ∧ (l.map Nat.factorial).prod = n.factorial}.Finite

def w861481 : Prop := w966583 → w907644

end w387988
