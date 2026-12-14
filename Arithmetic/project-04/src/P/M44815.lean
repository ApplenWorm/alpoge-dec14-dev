import P.M97399
set_option autoImplicit false

namespace w740347.w196953
open IntermediateField Filter w955610 Submodule Set
def w935359 : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] (z : σ → L), (⊤ : IntermediateField ℚ L).FG →
  IsTranscendenceBasis ℚ z → (∃ D, w196953 (k := ℚ) z D) ∧ ∀ z' D, w196953 (k := ℚ) z' D → v511422 D z ≠ 0
def w042696 : Prop := ∀ (E L σ : Type) [Field E] [w682062 E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), w196953 (k := ℚ) Z D₀ → w963519 ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, w307492 ℚ O u → w527511 D u ≠ 0 ∧ ∃ u' i D', w196953 (k := ℚ) u' D' ∧ w385141 (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (v511422 D' Z * u' i) * w527511 D u)
def w435170 : Prop := ∀ (Ω R ι ι' : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype ι'] (x : ι → R) (X : ι' → R) (s : ℕ), 0 < s →
  (∀ O, Over Ω O → w874281 O x ^ s ≤ w874281 O X) → (∀ j, X j ∈ span Ω (range x) ^ s) →
    ∀ᶠ c in atTop, span Ω (range x) ^ (s + c) ≤ span Ω (range X) * span Ω (range x) ^ c
def w618294 : Prop := ∀ (Ω Y R : Type) [Field Ω] [CharZero Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R]
  [FiniteDimensional Y R] κ (y : Fin κ → Y) (g : R) (j : ℕ), AlgebraicIndependent Ω y → adjoin Ω (range y) = ⊤ →
  (∀ O : ValuationSubring R, Over Ω O → O.valuation g ≤ max 1 (w874281 O (algebraMap Y R ∘ y)) ^ j) →
    Algebra.trace Y R g ∈ span Ω (insert 1 (range y)) ^ j
end w740347.w196953
