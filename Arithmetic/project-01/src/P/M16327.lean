import P.M57796

namespace w595962

open w807688 NumberField IntermediateField

abbrev w965667 : Type := List w340002 × List (List (w340002 × List ℕ))

def w807485 {K : w870640} (x : w965667) (A : w589644 K) : Prop := (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : w874488 A.X (Fin x.1.length), c.w375031 (0 : w207321 A).v207258 x.1.get ∧
    ∀ y : Fin x.1.length → w340002, (∃ P : w207321 A, c.w375031 P.v207258 y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def w205631 (b n : ℕ) {K : w870640} (A : w589644 K) : Prop := dim A ≤ b ∧ ∀ (w : w793557 K) (E : v200799 w), n < E.p → w966096 A w

def w162278 [Primcodable w340002] (β : ℕ → ℕ) : Prop := ∃ R : w340002 × ℕ → List w965667, Computable R ∧
  ∀ (α : w340002) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n → (discr ℚ⟮α⟯).natAbs ≤ n →
    (∀ x ∈ R (α, n), ∃ A : w589644 ℚ⟮α⟯, w205631 (β n) n A ∧ w807485 x A) ∧
      ∀ A : w589644 ℚ⟮α⟯, w205631 (β n) n A → ∃ x ∈ R (α, n), w807485 x A

def w196296 [Primcodable w340002] : Prop := (Computable₂ fun a b : w340002 => a + b) ∧ Computable₂ fun a b : w340002 => a * b

def w910376 : Prop := (∃ _ : Primcodable w340002, w196296) ∧ ∀ [Primcodable w340002], w196296 →
  (w313156.v878938 → ∀ b, w162278 fun _ => b) ∧ (w313156.w547078 → w162278 id)

end w595962
