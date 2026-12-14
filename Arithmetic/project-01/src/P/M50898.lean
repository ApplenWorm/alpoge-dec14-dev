import P.M82975

noncomputable section

open MvPolynomial

namespace w341306

def w449748 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (T : Finset Ω),
  ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ F : MvPolynomial (Fin n) (Subring.closure (T : Set Ω)), F.IsHomogeneous d →
    w209013 F → ∃ g : GL (Fin n) Ω, subst g.val (map (Subring.subtype _) F) ∈ s

def w838732 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s p m : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → K) (f : K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  (∃ l, aeval x (ψ l) ≠ 0) → AlgebraicIndependent ℚ τ → f ≠ 0 → (∀ O : ValuationSubring K, Over ℚ O → ∃ ρ,
    Frame ℚ O {z | ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) → O.valuation z = 1} τ ρ ∧
      ∀ i, f * v122109 τ i * ρ ^ m ∈ O) →
  ∃ (u : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), aeval x u ≠ 0 ∧ (∀ a, aeval x (w a) = aeval x u * τ a) ∧
    ∀ (F : Type) [Field F] [CharZero F] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      {v : Fin p → F | ∃ y : ι → F, (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) ∧ aeval y u ≠ 0 ∧
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) ∧
          ∀ a, v a = aeval y (w a) / aeval y u}.Finite

def w401930 : Prop := ∀ (n d p : ℕ) (K : Type) [Field K] [CharZero K] (x : w276638 n d → K) (τ : Fin p → K)
  (g : GL (Fin n) (AlgebraicClosure K)) (Q : v860484 n → Polynomial (MvPolynomial (Fin p) ℚ))
  (u₀ : MvPolynomial (w276638 n d) ℚ) (w : Fin p → MvPolynomial (w276638 n d) ℚ),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, aeval τ (Q α).leadingCoeff ≠ 0 ∧ (Q α).eval₂ ((algebraMap K (AlgebraicClosure K)).comp
    (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom)
      ((subst g.val (map (algebraMap K (AlgebraicClosure K)) (w596710 x))).coeff α) = 0) →
  ∃ u : MvPolynomial (w276638 n d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
    ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : w276638 n d → Ω,
      (∀ P : MvPolynomial (w276638 n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ a, v a = aeval y (w a) / aeval y u₀) → ∃ h : GL (Fin n) Ω, subst h.val (w596710 y) ∈ s

def w661825 : Prop := ∀ (n d : ℕ) (K : Type) [Field K] [CharZero K] (x : w276638 n d → K), 3 ≤ d →
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → ∃ u : MvPolynomial (w276638 n d) ℚ, aeval x u ≠ 0 ∧
    ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] (T : Finset F),
      (⊤ : IntermediateField ℚ F).FG → ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : w276638 n d → F,
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → w966096 O (w596710 y)) →
        (∀ P : MvPolynomial (w276638 n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 →
          ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (w596710 y)) ∈ s

structure w916778 : Prop where
  w296396 : w711768 → w401930
  w225722 : w629461 → w711768 → w996879 → w101886 → w838732 → w401930 → w661825
  w300911 : w711768 → w661825 → w449748

theorem w240704 (l : w916778) (e : w629461) (s : w711768) (g : w996879) (f : w101886) (x : w838732) :
    w449748 := l.w300911 s (l.w225722 e s g f x (l.w296396 s))

end w341306
