module
public import P.M43764

@[expose] public section

noncomputable section
namespace w439130.w843312
open NumberField Module Polynomial IntermediateField w439130.V w351061 w387988.w897473

def w932448 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  w887255 G t y → ∀ (Γ : Finset K) (w719322 : Finset k), ∃ (Γ₀ : Finset k) (B : k[X]), w719322 ⊆ Γ₀ ∧ B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : v294081 k F), w451606 z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (w972464 z₀ B).eval t' ≠ 0 → ∃ z : v294081 K F, w451606 z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y'

def w383581 : Prop := w932448 → v155653

def w317801 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : v354052 k K), w887255 G t y → 𝓑.t = t → ∃ (Γ : Finset k) (Γ' : Finset K),
    ∀ (F : Type) [Field F] [CharZero F] (z : v294081 k F), w451606 z Γ → ∀ (K' : Type) [Field K'] [Algebra F K']
      (t' y' : K'), w887255 (spec z G) t' y' → ∀ w : v294081 K K', w451606 w Γ' →
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) →
        w.val t = t' → w.val y = y' →
          ∃ (w457693 : v354052 F K') (e : 𝓑.v185394 ≃ w457693.v185394), w457693.t = t' ∧ ∀ a, w.val (𝓑.s a) = w457693.s (e a)

def w398056 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : v354052 k K), w030724 k K → w887255 G t y → 𝓑.t = t → 𝓑.v374654 → ∀ Γ'' : Finset K,
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : v294081 k F), w451606 z Γ → ∀ (K' : Type) [Field K']
      [Algebra F K'] (t' y' : K'), w887255 (spec z G) t' y' → ∃ w : v294081 K K', w451606 w Γ'' ∧
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) ∧
        w.val t = t' ∧ w.val y = y' ∧ ∀ a, v024771 F t' (w.val (𝓑.s a))

def w151659 : Prop := v748001 → v155653 → w398056

def w771734 : Prop := w317801 → w151659 → w240422

end w439130.w843312
