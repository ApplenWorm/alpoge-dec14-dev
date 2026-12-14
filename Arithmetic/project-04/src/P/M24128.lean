module
public import P.M63948

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Height Module IsDedekindDomain MvPolynomial

variable {g : ℕ}

structure w219925 (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) where
  ring : Subalgebra L K
  w045900 : ring.FG
  isFractionRing : IsFractionRing ring K
  coord : Fin g → ring
  isTranscendenceBasis : IsTranscendenceBasis L fun j => (coord j : K)
  coeff : ring
  coeff_ne_zero : coeff ≠ 0

namespace w219925

variable {L K : Type} [Field L] [Field K] [Algebra L K] (m : w219925 L K g)

def w484065 (s : L →+* ℂ) : ENNReal :=
  ∫⁻ z : Fin g → ℂ,
    ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
    (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

def v703907 : Prop := ∀ s : L →+* ℂ, 0 < m.w484065 s ∧ m.w484065 s < ⊤

end w219925

def w316878 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (c : L) : ℤ :=
  -WithZero.log (w.valuation L c)

def w886516 {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) : Prop :=
  ∀ c : L, w'.valuation L' (algebraMap L L' c) < 1 ↔ w.valuation L c < 1

def w823236 {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L']
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) (c : L') : ℝ :=
  -((w316878 w' c : ℝ) * w316878 w (Ideal.absNorm w.asIdeal : L) /
      w316878 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L))) *
    Real.log (Ideal.absNorm w.asIdeal)

def w052957 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] (O : ValuationSubring K')
    (c : K')
    (ω : ⋀[K']^g Ω[K'⁄L']) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K') (u : Fin n → Fin g → K'ˣ), (∀ j, a j ∈ O) ∧
    ω = c • ∑ j, a j • exteriorPower.ιMulti K' g
      (fun i => ((u j i : K')⁻¹) • KaehlerDifferential.D L' K' (u j i))

namespace w219925

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (m : w219925 L K g)

def w876779 (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K'] : ⋀[K']^g Ω[K'⁄L'] :=
  algebraMap K K' (m.coeff : K) • exteriorPower.ιMulti K' g
    (fun j => KaehlerDifferential.D L' K' (algebraMap K K' (m.coord j : K)))

def w588572 {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L'] [Field K'] [Algebra L' K']
    [Algebra K K'] (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L'))
    (O : ValuationSubring K') :
    Set ℝ :=
  {t : ℝ | ∃ c : L', c ≠ 0 ∧ w052957 O (algebraMap L' K' c) (m.w876779 L' K') ∧
    t = w823236 w w' c}

def w229363 (w : HeightOneSpectrum (𝓞 L)) : EReal :=
  ⨅ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
    (K' : Type) (_ : Field K') (_ : Algebra L K') (_ : Algebra L' K') (_ : Algebra K K')
    (_ : IsScalarTower L L' K') (_ : IsScalarTower L K K') (w' : HeightOneSpectrum (𝓞 L'))
    (_ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')))
    (_ : IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤) (_ : w886516 w w'),
    ⨆ (O : ValuationSubring K') (_ : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
      (_ : ∀ a : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O),
      sInf ((fun t : ℝ => (t : EReal)) '' m.w588572 w w' O)

def w548492 : EReal :=
  ((∑' w : HeightOneSpectrum (𝓞 L), (m.w229363 w).toENNReal : ENNReal) : EReal) -
    ((∑' w : HeightOneSpectrum (𝓞 L), (-m.w229363 w).toENNReal : ENNReal) : EReal)

def w309385 : EReal :=
  -(m.w548492 + ∑ s : L →+* ℂ, ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.w484065 s))

end w219925

def w798904 (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) :
    Ideal (MvPolynomial (w935068 g M) L) :=
  RingHom.ker (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
    fun c z => w304546 M τ z c)

def w211016 (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (M : ℕ) :
    Prop :=
  Ideal.map (MvPolynomial.map i) (w798904 L i τ M) = w798904 ℂ (RingHom.id ℂ) τ M

def w099430 (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ)
    (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) : Prop :=
  RingHom.ker ρ = w798904 L i τ M

def w508860 {L : Type} [Field L] {M : ℕ} (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) : IntermediateField L F :=
  IntermediateField.adjoin L
    (Set.range fun c => ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)))

def w792947 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      finrank ℚ L = d → w046480 i (w667951 M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) → w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          m.w309385 ≤ (((g + ε) * Real.log |(discr L : ℝ)| + C : ℝ) : EReal)

def w528059 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      finrank ℚ L = d → w046480 i (w667951 M τ) y →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) → w211016 L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 →
          m.w309385 ≤ ((2 * logHeight y + C : ℝ) : EReal)

theorem w434143 (hθ : w566884) (hc : w528059) : w792947 := by
  intro g ε hε
  obtain ⟨M₁, hM₁, h₁⟩ := hθ g ε hε
  obtain ⟨M₂, hM₂, h₂⟩ := hc g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := h₁ M hM (Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd) d
  obtain ⟨C₂, hC₂⟩ := h₂ M hM (Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd) d
  refine ⟨C₁ + C₂, fun τ hτ L _ _ i y hd hy hζ w799057 F _ _ ρ hρ m hm => ?_⟩
  have a₁ := hC₁ τ hτ L i y hd hy
  have a₂ := hC₂ τ hτ L i y hd hy hζ w799057 F ρ hρ m hm
  refine a₂.trans (EReal.coe_le_coe_iff.mpr ?_)
  linarith

end w439130.w611278
