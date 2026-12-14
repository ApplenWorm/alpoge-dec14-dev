module
public import P.M40813

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w292688
open NumberField IsDedekindDomain

section w062003
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

def w352740 (w : HeightOneSpectrum (𝓞 L)) : Set K :=
  {t | ∃ e : L, w.valuation L e ≤ 1 ∧ t = algebraMap L K e}

def w881428 (w : HeightOneSpectrum (𝓞 L)) {g m : ℕ} (u : Fin g → K) (s : K) (b : Fin m → K) :
    Subring K :=
  Subring.closure (w352740 w ∪ Set.range u ∪ {s⁻¹} ∪ Set.range b)

end w062003

def w613191 : Prop := w441746 →
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g δ l : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) (D : Fin g → Derivation L K K), l.Prime →
    (l : 𝓞 L) ∈ w.asIdeal → AlgebraicIndependent L u →
    FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
    Module.finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
    (∀ i j, D j (u i) = if i = j then 1 else 0) →
    ∃ (h : MvPolynomial (Fin g) L) (m : ℕ) (b : Fin m → K)
      (P : Fin m → Polynomial (MvPolynomial (Fin g) L)),
      (∀ d, w.valuation L (h.coeff d) ≤ 1) ∧ (∃ d, w.valuation L (h.coeff d) = 1) ∧
      MvPolynomial.aeval u h ≠ 0 ∧
      (∀ k, (P k).Monic ∧ (∀ i d, w.valuation L (((P k).coeff i).coeff d) ≤ 1) ∧
        ((P k).map (MvPolynomial.aeval u).toRingHom).eval (b k) = 0) ∧
      (∀ x : K, ∃ r ∈ w881428 w u (MvPolynomial.aeval u h) b,
        ∃ s ∈ w881428 w u (MvPolynomial.aeval u h) b, s ≠ 0 ∧ x * s = r) ∧
      ∀ j k, (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D j (b k) ∈
        w881428 w u (MvPolynomial.aeval u h) b

def w951020 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (g m : ℕ) (w : HeightOneSpectrum (𝓞 L))
    (h : MvPolynomial (Fin g) L) (P : Fin m → Polynomial (MvPolynomial (Fin g) L)) (Ω : Type)
    [Field Ω] [IsAlgClosed Ω] [Algebra L Ω],
    (∀ d, w.valuation L (h.coeff d) ≤ 1) → (∃ d, w.valuation L (h.coeff d) = 1) →
    (∀ k, (P k).Monic) →
    ∃ (E : IntermediateField L Ω) (_ : NumberField E) (w278660 : HeightOneSpectrum (𝓞 E))
      (u₀ : Fin g → E), w886516 w w278660 ∧ (∀ i, w278660.valuation E (u₀ i) ≤ 1) ∧
      w278660.valuation E (MvPolynomial.eval u₀ (h.map (algebraMap L E))) = 1 ∧
      ∀ k, (((P k).map (MvPolynomial.map (algebraMap L E))).map (MvPolynomial.eval u₀)).Splits

def w551644 : Prop :=
  ∀ (L K Ω : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field Ω] [Algebra K Ω]
    [Algebra L Ω] [IsScalarTower L K Ω] (E : IntermediateField L Ω) [FiniteDimensional L E]
    (g δ : ℕ) (u : Fin g → K),
    (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → AlgebraicIndependent L u →
    FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
    Module.finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
    let w936043 := IntermediateField.adjoin E (Set.range (algebraMap K Ω))
    let φ : K →+* w936043 := (algebraMap K Ω).codRestrict w936043
      (fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩)
    w765773 (algebraMap L E) (algebraMap L K) (algebraMap E w936043) φ ∧
      (∀ x : w936043, ∃ (n : ℕ) (e : Fin n → E) (y : Fin n → K),
        x = ∑ i, algebraMap E w936043 (e i) * φ (y i)) ∧
      AlgebraicIndependent E (φ ∘ u) ∧
      FiniteDimensional (IntermediateField.adjoin E (Set.range (φ ∘ u))) w936043 ∧
      Module.finrank (IntermediateField.adjoin E (Set.range (φ ∘ u))) w936043 ≤ δ

def w669034 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g m : ℕ)
    (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K) (h : MvPolynomial (Fin g) L) (b : Fin m → K)
    (P : Fin m → Polynomial (MvPolynomial (Fin g) L)) (u₀ : Fin g → L),
    AlgebraicIndependent L u → (∀ d, w.valuation L (h.coeff d) ≤ 1) →
    (∀ i, w.valuation L (u₀ i) ≤ 1) → w.valuation L (MvPolynomial.eval u₀ h) = 1 →
    (∀ k, (P k).Monic ∧ (∀ i d, w.valuation L (((P k).coeff i).coeff d) ≤ 1) ∧
      ((P k).map (MvPolynomial.aeval u).toRingHom).eval (b k) = 0 ∧
      ((P k).map (MvPolynomial.eval u₀)).Splits) →
    ∃ ev : w881428 w u (MvPolynomial.aeval u h) b →+* L,
      (∀ c : L, w.valuation L c ≤ 1 →
        ∀ hc : algebraMap L K c ∈ w881428 w u (MvPolynomial.aeval u h) b, ev ⟨_, hc⟩ = c) ∧
      (∀ i (hi : u i ∈ w881428 w u (MvPolynomial.aeval u h) b), ev ⟨u i, hi⟩ = u₀ i) ∧
      ∀ r, w.valuation L (ev r) ≤ 1

end w439130.w611278.w681870.w292688
