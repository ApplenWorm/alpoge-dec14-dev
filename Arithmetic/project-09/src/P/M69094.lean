import P.M63982

noncomputable section

namespace w439130.v861911.w063824

open MvPolynomial Module Height w408040.w064542

open Classical in
def w546604 : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (τ : Type) [Fintype τ] (Λ : Set τ) (z : τ → F) (q : ℕ)
    (y : Fin q → τ → F) (b : τ), (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → ∀ I : Fin (q + 1) → τ,
    v (w408040.w078202 z y I) / (∏ t, v (if I t ∈ Λ then z (I t) else z b)) * v (z b) ^ (q + 1) ≤
      ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (w544777 Λ z (Fin.cons z y) p.1 p.2)

def w489106 : Prop :=
  w319688 → w835178 → w771896 → w209464 → w675558 → w546604 →
    w815601 → w680961 → w493447 → w190725 → w453565 → w621356 → w360828

end w439130.v861911.w063824
