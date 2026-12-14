import P.M36082

noncomputable section

open MvPolynomial w439130.V.w052580 IntermediateField

namespace w439130.w843849

def v294300 {A : Type} [CommRing A] (t u v x y z : A) : A := (u ^ 2 + (t ^ 6 - 1) * v ^ 2) * x ^ 3 +
  (t ^ 6 - 1) * (u ^ 2 + 2 * (t ^ 6 - 1) * v ^ 2) * y ^ 3 + (t ^ 6 - 1) ^ 2 * (u ^ 2 + 3 * (t ^ 6 - 1) * v ^ 2) * z ^ 3

def w493455 (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) : Prop := ∀ (K' : Type) [Field K']
  [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] [FiniteDimensional K K'],
  (∀ O : ValuationSubring K', w556954 k n O → ∀ a : K', ∃ b : K, O.valuation a = O.valuation (algebraMap K K' b)) →
    ∀ (E : IntermediateField k K') (p : ℕ), 0 < p → ¬ w612203 k E p

def w356741 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (t u x y : K) : Prop :=
  adjoin k {t, u, x, y} = ⊤ ∧ AlgebraicIndependent k ![t, x, y] ∧ v294300 t u 1 x y 1 = 0

def Integral : Prop := ∀ (k : Type) [Field k] [CharZero k], ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (t u x y : K),
  w356741 k t u x y ∧ ∀ P : MvPolynomial (Fin 4) k, aeval ![t, u, x, y] P = 0 ↔ v294300 (X 0) (X 1) 1 (X 2) (X 3) 1 ∣ P

def v121160 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] (t u x y : K),
  w356741 k t u x y → w493455 k K 3

def w626559 : Prop := ∀ (F : Type) [Field F] [CharZero F], (⊤ : IntermediateField ℚ F).FG →
  {t : F | ∃ u v x y z : F, (u ≠ 0 ∨ v ≠ 0) ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ v294300 t u v x y z = 0}.Finite

def w807813 : Prop := ∀ (F : Type) [Field F] [CharZero F], (⊤ : IntermediateField ℚ F).FG →
  ∃ P : MvPolynomial (Fin 4) F, ¬ v294300 (X 0) (X 1) 1 (X 2) (X 3) 1 ∣ P ∧
    ∀ a : Fin 4 → F, v294300 (a 0) (a 1) 1 (a 2) (a 3) 1 = 0 → eval a P = 0

def w301457 : Prop := ∀ (F : Type) [Field F] (O : ValuationSubring F) (t u v x y z : F), O.valuation 6 = 1 →
  (u ≠ 0 ∨ v ≠ 0) → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → v294300 t u v x y z = 0 → O.valuation (t ^ 6 - 1) < 1 →
    ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2

def w905710 : Prop := ∀ (F : Type) [Field F] [CharZero F], (⊤ : IntermediateField ℚ F).FG →
  {t : F | ∀ O : ValuationSubring F, O.valuation 6 = 1 → O.valuation (t ^ 6 - 1) < 1 →
    ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2}.Finite

def w812490 {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (S : Set Ω) (π : Ω) : Prop :=
  π ≠ 0 ∧ O.valuation π < 1 ∧ ∀ a ∈ S, a ≠ 0 → ∃ j : ℤ, O.valuation a = O.valuation π ^ j

def w181357 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (ϖ : Ω), Transcendental L ϖ →
  (∃ O : ValuationSubring Ω, (∀ a : L, algebraMap L Ω a ∈ O) ∧ O.valuation ϖ < 1) ∧
    ∀ O : ValuationSubring Ω, (∀ a : L, algebraMap L Ω a ∈ O) → O.valuation ϖ < 1 → w812490 O (adjoin L {ϖ}) ϖ

def v717320 : Prop := ∀ (M Ω : Type) [Field M] [Field Ω] [Algebra M Ω] (O : ValuationSubring Ω) (ϖ r : Ω) (n : ℕ), 0 < n →
  w812490 O (Set.range (algebraMap M Ω)) ϖ → r ^ n ∈ Set.range (algebraMap M Ω) →
    O.valuation r ^ n = O.valuation ϖ → w812490 O (adjoin M {r}) r

def w259317 : Prop := ∀ (M Ω : Type) [Field M] [Field Ω] [Algebra M Ω] (O : ValuationSubring Ω) (ϖ r : Ω) (j : ℤ),
  O.valuation 2 = 1 → w812490 O (Set.range (algebraMap M Ω)) ϖ → r ^ 2 ∈ Set.range (algebraMap M Ω) →
    O.valuation r = O.valuation ϖ ^ j → w812490 O (adjoin M {r}) ϖ

def w542005 : Prop := ∀ (k K Ω : Type) [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower k K Ω] [Algebra.IsAlgebraic K Ω] (n : ℕ) (O : ValuationSubring Ω), w556954 k n O →
    w556954 k n (O.comap (algebraMap K Ω))

def w763646 : Prop := ∀ (L Ω : Type) [Field L] [CharZero L] [Field Ω] [Algebra L Ω] (ξ : Ω)
  [FiniteDimensional (adjoin L {ξ}) Ω] (O : ValuationSubring Ω) (S : Subfield Ω), (∀ a : L, algebraMap L Ω a ∈ O) →
    (∀ a ∈ S, a ∈ O) ∨ ∃ π ∈ S, w812490 O S π

def v761457 : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
  (M M' : IntermediateField k Ω) (π : Ω) (D : Derivation k Ω Ω), (∀ a : k, algebraMap k Ω a ∈ O) → M ≤ M' →
  (∀ a ∈ M', IsAlgebraic M a) → π ∈ M → w812490 O M' π → (∀ a ∈ M, a ∈ O → D a ∈ O) → ∀ a ∈ M', a ∈ O → D a ∈ O

def w971331 : Prop := ∀ (L Ω : Type) [Field L] [CharZero L] [Field Ω] [Algebra L Ω] (O : ValuationSubring Ω) (ξ w : Ω)
  (q : Polynomial L) (D : Derivation L Ω Ω), (∀ a : L, algebraMap L Ω a ∈ O) → Transcendental L ξ → q.natDegree ≤ 4 →
    w ^ 2 = Polynomial.aeval ξ q → D ξ = w → ∀ a ∈ adjoin L {ξ, w}, a ∈ O → D a ∈ O

def w570118 : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (L E : IntermediateField k Ω)
  (p : ℕ) (g : Fin p → E) (D₀ : Fin p → Derivation k E E) (D : Derivation L Ω Ω), L.FG → w502629 L Ω 1 →
  IsTranscendenceBasis k g → (∀ a i, D₀ a (g i) = if a = i then 1 else 0) → (∃ i, D (g i) ≠ 0) → ∃ ψ : Ω, ψ ≠ 0 ∧
    ∀ O : ValuationSubring Ω, (∀ a ∈ L, a ∈ O) → ∀ z : Fin p → E, (∀ i, (z i : Ω) ∈ O ∧ D (z i) ∈ O) →
      ψ * ((Matrix.of fun a i => D₀ a (z i)).det : E) ∈ O

def w768047 : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (L E : IntermediateField k Ω)
  (p : ℕ) (D : Derivation L Ω Ω), L.FG → w502629 L Ω 1 → D ≠ 0 → w612203 k E p →
    (∀ O : ValuationSubring Ω, (∀ a ∈ L, a ∈ O) → ∀ a ∈ E, a ∈ O → D a ∈ O) → ∀ a ∈ E, IsAlgebraic L a

def w305318 : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (t u x y s : Ω),
  AlgebraicIndependent k ![t, x, y] → v294300 t u 1 x y 1 = 0 → s ^ 3 = t ^ 6 - 1 → ∃ l : Fin 2 → Ω,
    AlgebraicIndependent k ![t, l 0, l 1] ∧ ∀ i, ∃ (ξ w : Ω) (q : Polynomial (adjoin k {s, t, l i})),
      Transcendental (adjoin k {s, t, l i}) ξ ∧ q.natDegree ≤ 4 ∧ w ≠ 0 ∧ w ^ 2 = Polynomial.aeval ξ q ∧
        ∀ a ∈ ({u, x, y} : Set Ω), a ∈ adjoin (adjoin k {s, t, l i}) {ξ, w}

def w514632 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] (t u x y : K),
  w356741 k t u x y → ∀ (K' : Type) [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
  [FiniteDimensional K K'],
  (∀ O : ValuationSubring K', w556954 k 3 O → ∀ a : K', ∃ b : K, O.valuation a = O.valuation (algebraMap K K' b)) →
    ∀ (E : IntermediateField k K') (p : ℕ), w612203 k E p →
      ∀ a ∈ E, IsAlgebraic (adjoin k {algebraMap K K' t}) a

def w706154 : Prop := ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (T r : κ) (x y β : K), T ≠ 0 →
  AlgebraicIndependent κ ![x, y] → β ∈ adjoin κ {x, y} →
    β ^ 2 * (x ^ 3 + algebraMap κ K (2 * T) * y ^ 3 + algebraMap κ K (3 * T ^ 2)) =
      algebraMap κ K r * (x ^ 3 + algebraMap κ K T * y ^ 3 + algebraMap κ K (T ^ 2)) → β = 0

def w955974 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] (t u x y : K),
  w356741 k t u x y → ∀ a : K, IsAlgebraic (adjoin k {t}) a → a ∈ adjoin k {t}

def w754080 : Prop := ∀ (κ K K' : Type) [Field κ] [CharZero κ] [Field K] [Field K'] [Algebra κ K] [Algebra κ K']
  [Algebra K K'] [IsScalarTower κ K K'] [FiniteDimensional K K'] (O : ValuationSubring K) (O₁ : ValuationSubring K'),
  (∀ a : K, IsAlgebraic κ a → a ∈ Set.range (algebraMap κ K)) →
  (∀ a : κ, algebraMap κ K a ∈ O ↔ algebraMap κ K' a ∈ O₁) → ∃ O' : ValuationSubring K',
    (∀ a : K, algebraMap K K' a ∈ O' ↔ a ∈ O) ∧ ∀ a : K', IsAlgebraic κ a → (a ∈ O' ↔ a ∈ O₁)

def v624580 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] (t u x y : K),
  w356741 k t u x y → ∀ (ϖ : K) (e : ℕ), (ϖ = t⁻¹ ∨ ∃ c : k, ϖ = t - algebraMap k K c) → 1 < e →
    ∃ O : ValuationSubring K, w556954 k 3 O ∧ O.valuation ϖ < 1 ∧ ∀ a : K, O.valuation a ^ e ≠ O.valuation ϖ

def w667881 : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (t : Ω)
  (E M : IntermediateField k Ω) (p : ℕ), Transcendental k t → t ∈ M → E ≤ M → (∀ a ∈ M, IsAlgebraic (adjoin k {t}) a) →
  (∀ (O : ValuationSubring Ω) (ϖ : Ω), (∀ a : k, algebraMap k Ω a ∈ O) → (ϖ = t⁻¹ ∨ ∃ c : k, ϖ = t - algebraMap k Ω c) →
    O.valuation ϖ < 1 → w812490 O M ϖ) → 0 < p → ¬ w612203 k E p

end w439130.w843849
