import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import P.M83666
import P.M19748

open w403962.v724242
namespace w595962

open NumberField CategoryTheory

def w926949 {K : w158202} (A B : w440208 K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : w620177 A →+ w620177 B), ∀ P,
    (φ P).w361092 = P.w361092 ≫ f.hom

def w574526 (g d n N : ℕ) : Prop :=
  ∀ (K : w158202) [NumberField K] (A : Fin (N + 1) → w440208 K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, w752377 (A i) = g) →
  (∀ i (w : w745039 K) (E : w758628 w), n < E.p → w145920 (A i) w) → ∃ a b, a ≠ b ∧
    w926949 (A a) (A b)

end w595962
