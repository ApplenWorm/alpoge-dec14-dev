import P.M14599

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092

def w710469 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
  ∃ (A : Subalgebra F F⸨X⸩) (χ : Fin 2 → A →ₐ[F] F) (I : Ideal A), w742906 g A ∧ v973109 A F = A ∧
    Function.Injective χ ∧ (I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (A ⧸ I) = 2) ∧ ∀ m : ℕ, 0 < m → ∃ η θ : F⸨X⸩,
      (w183589 m A η ∧ w939771 m χ η ∧ η.coeff 0 ≠ 0 ∧ ∀ σ, w681354 m A η σ) ∧
      (w183589 m A θ ∧ w939771 m χ θ ∧ θ.coeff 0 ≠ 0 ∧ ∀ v, w947869 m A θ v) ∧
      {v : FinitePlace F | v (θ.coeff 0) ≠ 1}.Finite

end w439130.w705092
