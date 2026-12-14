module
public import P.M24760
public import P.M73293

@[expose] public section

noncomputable section

namespace w387988.w533159

open NumberField IsDedekindDomain Module Polynomial w351061

section Defs

variable {F : Type} [Field F] [NumberField F]

def w831729 (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (-WithZero.log (v.valuation F y)).toNat

def w725331 (v : HeightOneSpectrum (𝓞 F)) (y : F) : ℕ :=
  (WithZero.log (v.valuation F y)).toNat

def w177803 (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w725331 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def w429849 (y : F) : ℝ :=
  (∑ᶠ v : HeightOneSpectrum (𝓞 F), (w831729 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ F

def w451769 {M : ℕ} (v : HeightOneSpectrum (𝓞 F)) (p q : Fin M → F) : Prop :=
  (∀ i, v.valuation F (p i) ≤ 1) ∧ (∀ i, v.valuation F (q i) ≤ 1) ∧
    (∀ i j, i ≠ j → v.valuation F (p i - p j) = 1) ∧ ∀ i j, i ≠ j → v.valuation F (q i - q j) = 1

end Defs

def w900622 (a b c : ℝ) : Set ℂ := {z | a * z.re + b * z.im = c}

def w321280 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : F),
    w177803 y ≤ ht y ∧ (y ≠ 0 → w429849 y ≤ ht y)

def w129513 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F)
      (v : HeightOneSpectrum (𝓞 F)) (z w : F),
    1 ≤ M → w451769 v p q → (∀ i, z ≠ p i) → (∀ i, w ≠ q i) →
      (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
      (1 < v.valuation F z ∨ 1 < v.valuation F w ∨ (∃ i, v.valuation F (z - p i) < 1) ∨
        ∃ i, v.valuation F (w - q i) < 1) →
      2 ≤ ∑ i, w831729 v (z - p i) + w725331 v z + ∑ i, w831729 v (w - q i) + w725331 v w

open scoped Classical in
def w742807 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M →
    Function.Injective p → Function.Injective q → ∃ C : ℝ, ∀ z w : F,
      (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        w579739 (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + C

def w933480 : Prop := w321280 → w129513 → w742807

def w939284 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], w904649 F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ (G : MvPolynomial (Fin 2) F) (B : ℝ), G ≠ 0 ∧ ∀ z : F,
      (∀ i, z ≠ p i) → (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        MvPolynomial.eval ![z, τ z] G ≠ 0 → ht z ≤ B

def w089255 : Prop :=
  w742807 → w387988.w239727 → w387988.w602345 → w939284

def w538257 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], w904649 F → ∀ (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    Function.Injective p → ∃ G : MvPolynomial (Fin 2) F, G ≠ 0 ∧ ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) → MvPolynomial.eval ![z, τ z] G = 0

def w036641 : Prop := w939284 → w538257

def w152890 : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F), finrank ℚ F = 2 ∧
    ∃ (τ : F ≃ₐ[ℚ] F) (j : F), j ^ 2 = -1 ∧ τ j = -j

def w220365 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → ∀ (τ : F ≃ₐ[ℚ] F) (j : F),
    j ^ 2 = -1 → τ j = -j → ∀ G : MvPolynomial (Fin 2) F, G ≠ 0 →
      ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∀ x y : ℚ,
        MvPolynomial.eval ![(x : F) + j * y, τ ((x : F) + j * y)] G = 0 →
          MvPolynomial.eval ![x, y] Q = 0

def w034260 : Prop :=
  w152890 → w220365 → w538257 → w641531

def w976398 : Prop := w561752 → w163657

def w157981 : Prop := w163657 → w306438

def w387089 : Prop :=
  ∀ f : ℚ[X], f.Separable → f.natDegree = 6 → {x : ℚ | ∃ y : ℚ, f.eval x = y ^ 2}.Finite

def w876525 : Prop := w043987 → w387089

def w492786 : Prop :=
  ∀ S : Set ℂ, w387988.w209991 S → 0 ∈ S → 1 ∈ S →
    {z ∈ S | z.im = 0}.Infinite → {z ∈ S | z.im ≠ 0}.encard ≤ 4

def w032317 : Prop := w387089 → w492786

def w811215 : Prop :=
  ∀ S : Set ℂ, w387988.w209991 S → ∀ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (S ∩ w900622 a b c).Infinite → (S \ w900622 a b c).encard ≤ 4

def w574449 : Prop := w492786 → w811215

def w020186 : Prop :=
  ∀ S : Set ℂ, w387988.w209991 S → ∀ (c : ℂ) (r : ℝ), 0 < r →
    (S ∩ Metric.sphere c r).Infinite → (S \ Metric.sphere c r).encard ≤ 4

def w729237 : Prop := w811215 → w020186

def w891970 : Prop :=
  w811215 → w020186 → w857489 ∧ w018618

end w387988.w533159
