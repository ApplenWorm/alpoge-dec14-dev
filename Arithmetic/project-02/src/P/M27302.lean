import P.M17344

open w403962.v724242
namespace w595962

open NumberField IntermediateField

abbrev w965667 : Type := List w687479 × List (List (w687479 × List ℕ))

def w807485 {K : w158202} (x : w965667) (A : w440208 K) : Prop :=
  (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : w874488 A.X (Fin x.1.length), c.w375031 (0 : w620177 A).v036027 x.1.get ∧
    ∀ y : Fin x.1.length → w687479, (∃ P : w620177 A, c.w375031 P.v036027 y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def w205631 (b n : ℕ) {K : w158202} (A : w440208 K) : Prop :=
  w752377 A ≤ b ∧ ∀ (w : w745039 K) (E : w758628 w), n < E.p → w145920 A w

end w595962
