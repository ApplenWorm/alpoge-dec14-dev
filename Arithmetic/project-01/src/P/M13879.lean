module
public import P.M37437

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module

def w486229 : Prop :=
  ∀ 𝒞 : Cone, ∃ C : ℝ, ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L'), (∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) →
    logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L' ≤
      𝒞.k₁ * logHeight t / finrank ℚ L + C

def Cone.w860856 (𝒞 : Cone) (g e d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
    finrank ℚ L' ≤ d → ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'),
      IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) → (∃ α, aeval (𝒞.w071940 t y) (𝒞.Δ α) ≠ 0) →
      t ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L + (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + C)

def w065085 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (ε C : ℝ), 𝒞.w860856 g e d ε C →
    𝒞.w738372 g e d ε fun D _ => g * D + C

def w561587 : Prop :=
  ∀ (𝒞 : Cone) (d : ℕ), ∃ C : ℝ, ∀ (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'], finrank ℚ L' ≤ d → ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'),
      IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) →
      Real.log |(discr L' : ℝ)| ≤
        finrank L L' * Real.log |(discr L : ℝ)| + C * (logHeight t + finrank ℚ L)

def w289442 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
      Real.log (max 1 (house (θ : L))) ≤ C * (1 + Real.log |(discr L : ℝ)|) ∧
      ∀ φ ψ : L →+* ℂ, φ ≠ ψ → 1 ≤ ‖φ θ - ψ θ‖

def w058280 : Prop :=
  ∀ (d : ℕ) (ι : Type) [Fintype ι], ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L],
    finrank ℚ L ≤ d → ∀ t : ι → L, t ≠ 0 → ∀ H : ℝ,
      C * (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H →
      ∃ s : L, s ≠ 0 ∧ (∀ a, IsIntegral ℤ (s * t a)) ∧
        ∀ φ : L →+* ℂ, ∃ a, H - C ≤ Real.log ‖φ (s * t a)‖ ∧ ∀ a', Real.log ‖φ (s * t a')‖ ≤ H + C

def w744224 : Prop :=
  ∀ (d : ℕ) (ι : Type) [Fintype ι], ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L],
    finrank ℚ L ≤ d → ∀ t : ι → L, t ≠ 0 → ∀ S : Finset Nat.Primes,
      ∃ s : L, s ≠ 0 ∧ (∀ a, IsIntegral ℤ (s * t a)) ∧
        (∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
          ∃ a, w.valuation L (s * t a) = 1) ∧
        logHeight ![(1 : L), s] ≤ C * (∑ a, logHeight ![(1 : L), t a] + Real.log |(discr L : ℝ)| +
          finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def w803854 : Prop :=
  ∀ (d g : ℕ) (ι : Type) [Fintype ι], ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L],
    finrank ℚ L ≤ d → ∀ (ω : ι → L) (S : Finset Nat.Primes), ω ≠ 0 → (∀ f, IsIntegral ℤ (ω f)) →
      (∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        ∃ f, w.valuation L (ω f) = 1) →
      ∃ A : ι → L, ∑ f, A f * ω f ^ g = 1 ∧
        (∀ f, ∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
          ((q : ℕ) : 𝓞 L) ∈ w.asIdeal → w.valuation L (A f) ≤ 1) ∧
        ∀ f, logHeight ![(1 : L), A f] ≤ C * (∑ f', logHeight ![(1 : L), ω f'] + Real.log |(discr L : ℝ)| +
          finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def w927058 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ S : Finset Nat.Primes, (∀ q ∈ S, d < (q : ℕ)) →
      ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
        (∀ q ∈ S, ¬ (q : ℕ) ∣ (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index) ∧
        logHeight ![(1 : L), (θ : L)] ≤ C * (Real.log |(discr L : ℝ)| +
          finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def w668779 : Prop :=
  ∀ d : ℕ, ∃ (c₀ : ℕ) (C : ℝ), 0 < c₀ ∧ ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ S : Finset Nat.Primes, ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
      (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≠ 0 ∧
      (∀ q ∈ S, padicValNat (q : ℕ) (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤
        padicValNat (q : ℕ) c₀) ∧
      logHeight ![(1 : L), (θ : L)] ≤ C * (Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def w127710 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ H : ℝ, C * (Real.log |(discr L : ℝ)| + 1) ≤ H →
      ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
        (∀ φ : L →+* ℂ, Real.log ‖φ θ‖ ≤ H + C) ∧
        (∀ φ ψ : L →+* ℂ, φ ≠ ψ → H - C ≤ Real.log ‖φ θ - ψ θ‖) ∧
        logHeight ![(1 : L), (θ : L)] ≤ finrank ℚ L * (H + C)

def w584420 : Prop :=
  ∀ (d g : ℕ) (ι : Type) [Fintype ι], ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L],
    finrank ℚ L ≤ d → ∀ (ω : ι → L) (B : ℝ),
      (∀ φ : L →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) → (∀ (φ : L →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L, ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (C * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L), A f] ≤ C * (∑ f', logHeight ![(1 : L), ω f'] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (B + 1))

def w068067 : Prop :=
  ∀ 𝒞 : Cone, ∃ C : ℝ, ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L'), (∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) →
    (∀ s : L, (∀ a, IsIntegral ℤ (s * t a)) → ∀ j, IsIntegral ℤ (algebraMap L L' s ^ 𝒞.wt j * y j)) ∧
    ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp C * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j

def w469476 : Prop :=
  ∀ (d : ℕ) (C₁ : ℝ), ∃ C₂ : ℝ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    (∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ → (∀ φ : L →+* ℂ, ‖φ θ‖ ≤ Real.exp C₁) →
      (∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C₁) ≤ ‖φ θ - ψ θ‖) →
      ∀ (α : L) (B : ℝ), (∀ φ : L →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
        ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
          ∀ k, |(c k : ℝ)| ≤ Real.exp (B + C₂)) ∧
    ∀ (θ : 𝓞 L), IntermediateField.adjoin ℚ {(θ : L)} = ⊤ → ∀ (q : Nat.Primes) (α : L),
      (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        w.valuation L α ≤ 1) →
      ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * (θ : L) ^ (k : ℕ) ∧
        ∀ k, c k ≠ 0 → -(padicValNat (q : ℕ)
          (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) ≤ padicValRat (q : ℕ) (c k)

def w268429 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (q : ℕ), q.Prime →
    ∃ m ≤ finrank ℚ L * padicValNat q (finrank ℚ L * finrank ℚ L).factorial, ∃ x : 𝓞 L, ∀ y : 𝓞 L,
      ∃ P : Polynomial ℤ, (q : 𝓞 L) ^ m * y - Polynomial.aeval x P ∈
        Ideal.span {(q : 𝓞 L) ^ (m + 1)}

def w358489 : Prop := w268429 → w668779

end w439130.w611278
