module
public import P.M42305

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

structure w651927.w882065 {g M : ℕ} (T : w651927 g M) : Prop where
  w296879 : T.Φ = Polynomial.cyclotomic (8 * M ^ 2) ℤ
  w341480 : ∀ σ : w935068 g 2 → w935068 g M, w908040 σ → w890875 M σ ≠ 0 →
    ∃ k, T.ρ (T.ch k) = algebraMap (w034115 g) (w951984 g) (w890875 M σ).1
  w934578 : ∀ f : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, T.ch T.k₂ * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁} →
    ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁}

end w439130.w611278
