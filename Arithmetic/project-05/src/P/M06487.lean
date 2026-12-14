module
public import P.M95130
public import P.M73293
public import P.M77892

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

def w400415 : Prop :=
  ∀ (f : ℤ[X]) (z : ℂ), f.Monic → aeval z f = 0 → (∀ w : ℂ, aeval w f = 0 → ‖w‖ ≤ ‖z‖) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (α : 𝓞 F), Algebra.adjoin ℚ {(α : F)} = ⊤ ∧
      finrank ℚ F ≤ f.natDegree ∧ aeval α f = 0 ∧ house (α : F) = ‖z‖

def w794671 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F), Algebra.adjoin ℚ {(α : F)} = ⊤ →
    log |(discr F : ℝ)| ≤ (finrank ℚ F : ℝ) * ((finrank ℚ F : ℝ) - 1) * log (2 * max 1 (house (α : F)))

def w406712 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), log (house x) / finrank ℚ F ≤ ht x

def w986887 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y : 𝓞 F), ht (y : F) ≤ log (max 1 (house (y : F)))

def w709986 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℤ[X]) (x : F),
    house (aeval x p) ≤ ∑ k ∈ Finset.range (p.natDegree + 1), |(p.coeff k : ℝ)| * house x ^ k

def w751194 : Prop :=
  ∀ (f : ℤ[X]) (R : ℝ), f.Monic → 0 ≤ R → (∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R) →
    ∀ k : ℕ, k ≤ f.natDegree → |(f.coeff k : ℝ)| ≤ (f.natDegree.choose k : ℝ) * R ^ (f.natDegree - k)

def w113906 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F) (f : ℤ[X]) (i : ℤ) (v : HeightOneSpectrum (𝓞 F)),
    aeval α f = 0 → f.eval i ≠ 0 → w707597 (f.eval i) → v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
    ¬ v.asIdeal ∣ Ideal.span {aeval α (derivative f)} → v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}

def w477329 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : 𝓞 F) (ψ : (𝓞 F)[X]) (f : ℤ[X]) (u r : ℕ) (i y : ℤ)
    (v : HeightOneSpectrum (𝓞 F)), f.map (Int.castRingHom (𝓞 F)) = (X - Polynomial.C α) ^ u * ψ → 1 ≤ u → u < r →
    f.eval i = y ^ r → f.eval i ≠ 0 → v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
    ¬ v.asIdeal ∣ Ideal.span {ψ.eval α} → v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}

def w193525 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α β : 𝓞 F) (J : ℕ), β ≠ 0 → (∀ i : ℕ, i < J → α ≠ (i : 𝓞 F)) →
    (∀ i : ℕ, i < J → ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ Ideal.span {α - (i : 𝓞 F)} →
      v.asIdeal ∣ Ideal.span {β} ∨ v.asIdeal ^ 2 ∣ Ideal.span {α - (i : 𝓞 F)}) →
    w372658 (w596286 J) (α : F) ≤ J * (ht (α : F) + log (2 * J)) / 2 + ht (β : F)

def w675757 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ (J : ℕ) (R : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (f.map (Int.castRingHom ℚ)).Separable →
    (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ w707597 (f.eval (i : ℤ))) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R

def w901552 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ (J : ℕ) (R : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r →
    (¬ ∃ c : ℤ, f = (X + Polynomial.C c) ^ r) →
    (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∀ z : ℂ, aeval z f = 0 → ‖z‖ ≤ R

def w194131 : Prop :=
  ∀ r : ℕ, 1 ≤ r →
    (∃ (J : ℕ) (B : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r → (f.map (Int.castRingHom ℚ)).Separable →
      (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ w707597 (f.eval (i : ℤ))) → ∀ k : ℕ, |(f.coeff k : ℝ)| ≤ B) →
    ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r → (f.map (Int.castRingHom ℚ)).Separable →
      ¬ ∀ i : ℕ, i < M → w707597 (f.eval (i : ℤ))

def w091986 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (∃ (J : ℕ) (B : ℝ), ∀ f : ℤ[X], f.Monic → f.natDegree = r → (¬ ∃ c : ℤ, f = (X + Polynomial.C c) ^ r) →
      (∀ i : ℕ, i < J → f.eval (i : ℤ) ≠ 0 ∧ ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∀ k : ℕ, |(f.coeff k : ℝ)| ≤ B) →
    ∃ M : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = r →
      (∀ i : ℕ, i < M → ∃ y : ℤ, f.eval (i : ℤ) = y ^ r) → ∃ c : ℤ, f = (X + Polynomial.C c) ^ r

def w027797 : Prop :=
  w814531 → w400415 → w794671 → w406712 → w986887 → w709986 → w751194 →
    w113906 → w193525 → w675757

def w177054 : Prop :=
  w814531 → w400415 → w794671 → w406712 → w986887 → w709986 → w751194 →
    w477329 → w193525 → w901552

def w841501 : Prop := w675757 → w751194 → w194131 → w798429

def w908031 : Prop := w901552 → w751194 → w091986 → w215380

def w103766 : Prop := w798429 → w345383

def w760401 (S : Set ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ z ∈ S, MvPolynomial.eval ![z.re, z.im] P = 0

def w147427 (k : ℚ) (S : Set ℂ) : Prop :=
  ∀ z ∈ S, ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * ((Real.sqrt k : ℝ) : ℂ) * Complex.I

def w545559 : Prop :=
  ∀ S : Set ℂ, w209991 S → 0 ∈ S → 1 ∈ S → (∃ z ∈ S, z.im ≠ 0) →
    ∃ k : ℚ, 0 < k ∧ w147427 k S

def w181707 : Prop :=
  w545559 →
    (∀ k : ℚ, 0 < k → ∀ S : Set ℂ, w209991 S → 0 ∈ S → 1 ∈ S → w147427 k S → w760401 S) →
    ∀ S : Set ℂ, w209991 S → w760401 S

def w964185 : Prop :=
  ∀ k : ℚ, 0 < k → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K ≃ₐ[ℚ] K) (τ : K →+* ℂ),
    (∀ x : K, τ (σ x) = starRingEnd ℂ (τ x)) ∧ (∀ x, σ x = x → ∃ q : ℚ, x = q) ∧
      ∀ a b : ℚ, ∃ x : K, τ x = (a : ℂ) + (b : ℂ) * ((Real.sqrt k : ℝ) : ℂ) * Complex.I

def w293232 : Prop :=
  ∀ (K : Type) [Field K] (p : Fin 100 → K × K), ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ P.totalDegree ≤ 13 ∧
    ∀ j, MvPolynomial.eval ![(p j).1, (p j).2] P = 0

def w524044 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (B : ℝ), {x : K | ht x ≤ B}.Finite

def w081094 {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (T : Set K) : Prop :=
  ∀ z ∈ T, ∀ w ∈ T, ∃ t : ℚ, (z - w) * σ (z - w) = (t : K) ^ 2

def w907789 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (σ : K ≃ₐ[ℚ] K) (T : Set K) (p : Fin 100 → K)
    (P : MvPolynomial (Fin 2) K) (f : ℚ[X]) (A : Finset K),
    w081094 σ T → (∀ j, p j ∈ T) → Function.Injective p → P ≠ 0 → P.totalDegree ≤ 13 →
    (∀ j, MvPolynomial.eval ![p j, σ (p j)] P = 0) →
    A = Finset.univ.image p ∪ Finset.univ.image (fun j => σ (p j)) →
    f.map (algebraMap ℚ K) = ∏ a ∈ A, (X - Polynomial.C a) →
    ∃ c₀ : ℝ, ∀ z ∈ T, z ∉ A → MvPolynomial.eval ![z, σ z] P ≠ 0 →
      w372658 f z ≤ ((f.natDegree : ℝ) - 22) * ht z + c₀

def w315267 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (T : Set K), (∀ x, σ (σ x) = x) →
    (∀ x, σ x = x → ∃ q : ℚ, x = q) → w081094 σ T →
    ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ {z ∈ T | MvPolynomial.eval ![z, σ z] P ≠ 0}.Finite

def w633743 : Prop := w194214 → w293232 → w524044 → w907789 → w315267

def w255553 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (τ : K →+* ℂ) (S : Set ℂ),
    (∀ x : K, τ (σ x) = starRingEnd ℂ (τ x)) → S ⊆ Set.range τ →
    (∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧ {z : K | τ z ∈ S ∧ MvPolynomial.eval ![z, σ z] P ≠ 0}.Finite) →
    w760401 S

def w913868 : Prop :=
  w023027 → w545559 → w181707 → w964185 → w315267 → w255553 → w298221

end w387988
