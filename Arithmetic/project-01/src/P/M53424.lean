module
public import P.M21372
public import P.M53833

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open w681870 Dual w561494 NumberField IsDedekindDomain Module Polynomial
open scoped NNReal ENNReal

abbrev w186652 : Type := IntermediateField ℚ w687479

def w230632 (c : w687479) (n : ℕ) : Prop := ∃ c', IsIntegral ℤ c' ∧ c * c' = n

variable {G g : ℕ}

def w299500 (L : w186652) (P : MvPolynomial (Fin G) w687479) : Prop := ∀ d, P.coeff d ∈ L ∧ IsIntegral ℤ (P.coeff d)

abbrev w021680 (u₀ : Fin G → ℤ) : MvPolynomial (Fin G) w687479 →+* w687479 := MvPolynomial.eval fun i => u₀ i

structure w148481 (L : w186652) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : MvPolynomial (Fin G) w687479)
    (Φ : (MvPolynomial (Fin G) w687479)[X]) : Prop where
  monic : Φ.Monic
  degree : Φ.natDegree ≤ δ
  w012600 : w299500 L l ∧ ∀ i, w299500 L (Φ.coeff i)
  leading : w230632 (w021680 u₀ l) n
  simple : ∃ a b r, (∀ i, w299500 L (coeff a i) ∧ w299500 L (coeff b i)) ∧ a * Φ + b * derivative Φ = C r ∧
    w230632 (w021680 u₀ r) n

variable [Algebra w687479 ℂ]

abbrev v929462 (K : w186652) : K →+* ℂ := (algebraMap w687479 ℂ).comp (algebraMap K w687479)

def w847327 (σ : ℂ ≃+* ℂ) (L : w186652) : Prop := ∀ c, σ (v929462 L c) = v929462 L c

def w779523 {J : Type} (t : J → ℂ) (y : ℂ) : Prop :=
  IsAlgebraic (IntermediateField.adjoin w687479 (Set.range t)) y

def w040142 (s : w267866) (w : Valuation ℂ ℝ≥0) {J : Type} (T : J → ℂ) : Prop :=
  ∀ P : MvPolynomial J w687479, w (MvPolynomial.aeval T P) = P.support.sup fun d => s.v (P.coeff d)

def v080867 {F : Type} [Field F] (φ : F) (x : Fin g → F) (χ : F →+* ℂ) (D : Fin g → Derivation w687479 ℂ ℂ) : ℂ :=
  χ φ * (Matrix.of fun k j => D k (χ (x j))).det

structure w836735 (L : w186652) (m : ℕ) {J : Type} [Fintype J] (θ θ' : J → w687479) : Prop where
  w012600 : ∀ j, θ j ∈ L ∧ IsIntegral ℤ (θ j) ∧ IsIntegral ℤ (m * θ' j)
  one : ∑ j, θ j * θ' j = 1
  zero : ∀ σ : ℂ ≃+* ℂ, ¬w847327 σ L → ∑ j, σ (algebraMap w687479 ℂ (θ j)) * algebraMap w687479 ℂ (θ' j) = 0

section
variable {W ι : Type} (p : W → ι → ℂ)

def w581457 (σ : ℂ ≃+* ℂ) (b b' : W) : Prop := ∃ κ : ℂ, (fun i => σ (p b i)) = κ • p b'

def v801307 (B : Subfield ℂ) (b : W) : Prop := ∀ i j, p b i / p b j ∈ B

def w822559 [Add W] [Fintype ι] (n : ℕ) : Prop := ∃ (S : ι × ι → (ι × ι) × ι × ι → w687479) (T : ι × ι → ι × ι → w687479),
  (∀ a t, IsIntegral ℤ (S a t)) ∧ (∀ t a, IsIntegral ℤ (T t a)) ∧ ∀ b c, ∃ y : ι → ℂ,
    (∀ a : ι × ι, p (b + c) a.1 * y a.2 = ∑ t, S a t • (p b t.1.1 * p b t.1.2 * (p c t.2.1 * p c t.2.2))) ∧
    ∀ t : ι × ι, n * (p b t.1 ^ 2 * p c t.2 ^ 2) = ∑ a, T t a • (p (b + c) a.1 * y a.2)

def v834387 (G : ℕ) : Prop := ∀ e : Option (Option (Fin G)) → ι, ∃ (P : MvPolynomial _ w687479) (d : ℕ), P ≠ 0 ∧
  P.IsHomogeneous d ∧ ∀ b, MvPolynomial.aeval (p b ∘ e) P = 0

variable (f : Option (Fin G) → ι)

def v455516 (b : W) (i : ι) : ℂ := p b i / p b (f none)

def v456095 (b : W) (i : Fin G) : ℂ := v455516 p f b (f (some i))

def w161533 (L : w186652) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : ι → MvPolynomial (Fin G) w687479)
    (Φ : ι → (MvPolynomial (Fin G) w687479)[X]) : Prop := ∀ i, w148481 L δ n u₀ (l i) (Φ i) ∧ ∀ b, p b (f none) ≠ 0 →
  (Φ i).eval₂ (MvPolynomial.aeval (v456095 p f b)).toRingHom (MvPolynomial.aeval (v456095 p f b) (l i) * v455516 p f b i) = 0
end

variable {K : w186652} (A : w864268 K)

variable {A} in
def v720516 (σ : ℂ ≃+* ℂ) (P P' : A.v566686 (v929462 K)) : Prop := ∃ h, A.w565484 (σ : ℂ →+* ℂ) h P = P'

structure v748001 (L : w186652) (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ) where
  p : W → ι → ℂ
  down : W →+ A.v566686 (v929462 K)
  up : A.v566686 (v929462 K) → W
  f : Option (Fin G) → ι
  le : K ≤ L
  ne : n ≠ 0
  w569489 : ∀ b, p b ≠ 0
  down_up : ∀ a, down (up a) = a
  w898501 : ∀ σ, w847327 σ L → ∀ b, ∃ b', w581457 p σ b b'
  w736079 : ∀ σ, w847327 σ L → ∀ b b' c c', w581457 p σ b b' → w581457 p σ c c' → w581457 p σ (b - c) (b' - c')
  w039551 : ∀ σ, w847327 σ L → ∀ b b', w581457 p σ b b' → v720516 σ (down b) (down b')
  w787028 : ∀ σ, w847327 σ L → ∀ a a', v720516 σ a a' → w581457 p σ (up a) (up a')
  w881236 : w822559 p n
  dependent : v834387 p G
  equations : ∃ u₀ l Φ, w161533 p f L δ n u₀ l Φ
  w630204 : ∃ b χ, p b (f none) ≠ 0 ∧ AlgebraicIndependent w687479 (v456095 p f b) ∧ w405265 (down b) χ

def w306002 (φ : A.v777681) (x : Fin g → A.v777681) : Prop :=
  (∀ (P : A.v566686 (v929462 K)) χ, w405265 P χ →
    ∃ χ', w405265 (-P) χ' ∧ ∀ y, χ' y ∈ IntermediateField.adjoin w687479 (Set.range χ)) ∧
  ∀ (P R : A.v566686 (v929462 K)) χ χ' (B : IntermediateField w687479 ℂ), w405265 P χ → w405265 R χ' → (∀ y, χ' y ∈ B) →
    AlgebraicIndependent B (χ ∘ x) → ∃ ζ, w405265 (P + R) ζ ∧
      (∀ y, ζ y ∈ IntermediateField.adjoin w687479 (Set.range χ ∪ Set.range χ')) ∧ ∀ D : Fin g → Derivation w687479 ℂ ℂ,
        (∀ k y, D k (χ' y) = 0) → v080867 φ x ζ D = v080867 φ x χ D ∨ v080867 φ x ζ D = -v080867 φ x χ D

omit [Algebra w687479 ℂ]

def w041309 (c : ℕ → ℕ → ℕ) : Prop := ∀ (K : w186652) [NumberField K] (A : w864268 K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.w428201 w) → A.dim ≠ 0 →
    ∃ (_ : Algebra w687479 ℂ) (L : w186652) (_ : NumberField L) (W ι : Type) (_ : AddCommGroup W) (_ : Fintype ι)
      (G δ n : ℕ), Nonempty (v748001 A L W ι G δ n) ∧ Fintype.card ι * δ ≤ c A.dim (finrank ℚ K) ∧
        max (Real.log n) (Real.log |(discr L : ℝ)|) ≤ c A.dim (finrank ℚ K) *
          (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)

end w439130.w611278.v274497
