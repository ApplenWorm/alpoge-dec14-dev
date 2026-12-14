import P.M99403
import P.M71333

noncomputable section

open NumberField Module

namespace w341306.w618655

def w969249 : Prop := ∀ (b c m p N : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (y : ι → K) (τ : Fin p → K)
  (u : Fin c → Fin p → K) (J ξ : Fin c → K) (f : K), c ≤ b → m ≤ b → 0 < N → f ≠ 0 → (∀ a, τ a ≠ 0) →
  (∀ j, ξ j ≠ 0 ∧ J j ≠ 0 ∧ ∀ i, u j i ≠ 0) →
  w310941 b (fun _ : Unit => (0 : K)) (fun j (i : Option (Fin p)) => J j ^ m / f / i.elim 1 τ) (fun _ _ => 0) →
  w310941 b y (fun j => w641148 ((J j * ξ j) ^ m / f) τ (u j) (ξ j)) (fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹) →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) → ∃ a a',
    Height.logHeight (v122109 τ) ≤ m * w439130.V.w449595 J u a a' + finrank ℚ K * (b + 3) ^ 3 * (1 + Real.log N)

structure w177677 : Prop where
  w169200 : w251307 → w969249
  w919206 : w087046 → w903617 → w210951 → w969249 → w439130.v819083.w864398 → w181619

end w341306.w618655
