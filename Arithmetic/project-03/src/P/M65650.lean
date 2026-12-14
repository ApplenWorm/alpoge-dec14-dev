module
public import P.M99851

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain MvPolynomial MeasureTheory

def w772838 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    ∑ s : L →+* ℂ, Real.log ‖s c‖ = Real.log |(Algebra.norm ℚ c : ℝ)|

def w590311 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (c : L), c ≠ 0 →
    (Function.support fun w : HeightOneSpectrum (𝓞 L) =>
        (w316878 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)).Finite ∧
      ∑ᶠ w : HeightOneSpectrum (𝓞 L), (w316878 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal) =
        Real.log |(Algebra.norm ℚ c : ℝ)|

def w815007 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m : w219925 L K g) (c : L)
    (hc : c ≠ 0) (s : L →+* ℂ), (m.smul c hc).w484065 s = (‖s c‖₊ : ENNReal) ^ 2 * m.w484065 s

def w543717 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : w219925 L K g)
    (c : L) (hc : c ≠ 0) (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L K K'],
    (m.smul c hc).w876779 L' K' = algebraMap L K' c • m.w876779 L' K'

def w185952 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
    (m m' : w219925 L K g), m.w379608 m' →
    ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K'] [Algebra L K']
      [IsScalarTower L L' K'] [IsScalarTower L K K'], m.w876779 L' K' = m'.w876779 L' K'

def w433135 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : w219925 L K g)
    (c : L) (hc : c ≠ 0) (w : HeightOneSpectrum (𝓞 L)),
    (m.smul c hc).w229363 w =
      m.w229363 w + ((-((w316878 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) : ℝ) : EReal)

def w025282 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : w219925 L K g),
    m.v703907 → (Function.support m.w229363).Finite → (∀ w, m.w229363 w ≠ ⊤ ∧ m.w229363 w ≠ ⊥) →
    m.w309385 = ((-((∑ᶠ w : HeightOneSpectrum (𝓞 L), (m.w229363 w).toReal) +
      ∑ s : L →+* ℂ, (1 / 2 : ℝ) * Real.log (m.w484065 s).toReal) : ℝ) : EReal)

def w555912 : Prop :=
  ∀ (g : ℕ) (P : MvPolynomial (Fin g) ℂ), P ≠ 0 → volume {z : Fin g → ℂ | eval z P = 0} = 0

def w288396 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : w219925 L K g),
    m.ring ≤ m'.ring → (∀ j, (m.coord j : K) = m'.coord j) → (m.coeff : K) = m'.coeff →
    ∀ s : L →+* ℂ, m.w484065 s = m'.w484065 s

def w079208 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : w219925 L K g),
    m.ring = m'.ring → m.w379608 m' → ∀ s : L →+* ℂ, m.w484065 s = m'.w484065 s

def w896480 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [Field K] [Algebra L K] (m m' : w219925 L K g),
    ∃ n n' : w219925 L K g, m.ring ≤ n.ring ∧ (∀ j, (m.coord j : K) = n.coord j) ∧
      (m.coeff : K) = n.coeff ∧ m'.ring ≤ n'.ring ∧ (∀ j, (m'.coord j : K) = n'.coord j) ∧
      (m'.coeff : K) = n'.coeff ∧ n.ring = n'.ring

def w581263 : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ → ∀ (c : w935068 g M) (z w : Fin g → ℂ),
    Differentiable ℂ fun t : ℂ => w304546 M τ (z + t • w) c

def w101391 : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    (w798904 L i τ M).IsPrime

def w539907 : Prop :=
  ∀ (g M : ℕ), 0 < g → ∀ (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    ∀ P ∈ w798904 L i τ M, ∀ d : ℕ, homogeneousComponent d P ∈ w798904 L i τ M

def w122312 : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), w137641 τ →
    X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : w935068 g M) ∉ w798904 L i τ M

def w400682 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∃ x : Fin g → w508860 hM ρ, IsTranscendenceBasis L x

def w962904 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F),
        w099430 L i τ M F ρ → ∃ m : w219925 L (w508860 hM ρ) g, m.v703907

def w470412 : Prop := w581263 → w101391

def w895359 : Prop := w555912 → w288396

def w192068 : Prop := w555912 → w079208

def w525088 : Prop := w543717 → w433135

def w744743 : Prop :=
  w539907 → w101391 → w400682

def w139841 : Prop := w400682 → w962904

def w195410 : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] (g : ℕ) (x : Fin g → K'),
    IsTranscendenceBasis L' x → (⊤ : IntermediateField L' K').FG →
    ∀ (w' : HeightOneSpectrum (𝓞 L')) (t : L'), t ≠ 0 →
    w'.valuation L' t < 1 →
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ a : K', ∃ k : ℕ, algebraMap L' K' (t ^ k) * a ∈ O) ∧
      ∃ b : K', b ≠ 0 ∧ ∀ (c : K') (ω : ⋀[K']^g Ω[K'⁄L']), w052957 O c ω →
        ∃ a ∈ O, ω = (c * b * a) • exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (x j)

def w389665 : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m : w219925 L K g)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type)
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K'] [IsScalarTower L K K']
    (w' : HeightOneSpectrum (𝓞 L')),
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) →
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ → w886516 w w' →
    (m.w319386 (K' := K') w w').Nonempty

def w632990 : Prop := w195410 → w389665

end w439130.w611278
