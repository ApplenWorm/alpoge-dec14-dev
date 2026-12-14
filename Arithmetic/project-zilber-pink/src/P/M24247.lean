import P.M95596

set_option autoImplicit false
noncomputable section
namespace w581521.N
open MvPolynomial w810138.w250134
variable {σ L : Type} [Field L] [CharZero L] (T : σ → L)

def w854281 (𝔪 : Ideal (w455416 T)) (O : ValuationSubring L) : Prop := (∃ π, Prime π ∧ Over (w059768 T) π O) ∧
  ∀ a : w455416 T, O.valuation a < 1 → a ∈ 𝔪
def w859874 (𝔪 : Ideal (w455416 T)) (f : L) : Prop := ∃ a : w455416 T, a ∉ 𝔪 ∧ (a : L) ∈ IntermediateField.adjoin (v436134 T) {f} ∧ a * f ∈ w455416 T
def w265173 (O : ValuationSubring L) (K : IntermediateField (v436134 T) L) : Prop := ∀ ι : K →ₐ[v436134 T] L,
  (∀ b : K, (b : L) ∈ w455416 T → O.valuation (ι b - b) < 1) → ∀ b, ι b = b
def v783589 (P : ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L], (σ → L) → Prop) : Prop :=
  ∀ (σ L : Type) [Fintype σ] [Nonempty σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T → P σ L T

def w153365 : Prop := v783589 fun _ _ _ _ _ T => ∀ (𝔪 : Ideal (w455416 T)) f, 𝔪.IsPrime → (∀ O, w854281 T 𝔪 O → f ∈ O) → w859874 T 𝔪 f
def w951829 : Prop := v783589 fun _ L _ _ _ T => ∀ (O : ValuationSubring L) π (K : IntermediateField (v436134 T) L) [FiniteDimensional (v436134 T) K]
  (δ : Derivation ℤ L L), Prime π → Over (w059768 T) π O → w265173 T O K → (∀ i, δ (T i) ∈ O) → ∀ b ∈ K, b ∈ O → δ b ∈ O
def w255217 : Prop := v783589 fun σ L _ _ _ T => ∀ (𝔪 : Ideal (w455416 T)) (K : IntermediateField (v436134 T) L) [FiniteDimensional (v436134 T) K]
  (ι ι' : K →ₐ[v436134 T] L) (η : K) (Q : Polynomial (MvPolynomial σ ℤ)) (ν : σ →₀ ℕ), 𝔪.IsPrime →
  (∀ O, w854281 T 𝔪 O → w265173 T O ι.fieldRange ∧ w265173 T O ι'.fieldRange) → (η : L) ∈ w455416 T → Q.eval₂ (w059768 T) (ι η - ι' η) = 0 →
  ν.degree = (Q.coeff 0).totalDegree → (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : w455416 T) ∉ 𝔪 →
    ∃ (b : K) (c : w455416 T), (b : L) ∈ w455416 T ∧ (c : L) = ι b - ι' b ∧ c ∉ 𝔪
def w632331 : Prop := v783589 fun σ L _ _ _ T => ∀ (i₀ : σ) (E : ℕ) (O : ValuationSubring L) (s : Finset L) (ι : L ≃+* L), 0 < E →
  Over (w059768 T) (X i₀) O → (∀ i, ι (T i) = T i) → (∀ b ∈ w455416 T, O.valuation (ι b - b) < 1) → ∃ κ : L ≃+* L,
    κ (T i₀ ^ E) = T i₀ ^ E ∧ (∀ i, i ≠ i₀ → κ (T i) = T i) ∧ (∀ b ∈ w455416 T, O.valuation (κ b - b) < 1) ∧ ∀ b ∈ s, ι b = (κ ^ E) b
def w999565 : Prop := v783589 fun σ L _ _ _ T => ∀ (i₀ : σ) (𝔪 : Ideal (w455416 T)) (φ : L) (A : ℕ), 𝔪.IsPrime → φ ≠ 0 →
  ((A.factorial : ℕ) : w455416 T) ∉ 𝔪 → (∀ O, w854281 T 𝔪 O → w265173 T O (IntermediateField.adjoin (v436134 T) {φ})) → w859874 T 𝔪 φ →
  w859874 T 𝔪 (T i₀ ^ A / φ) → ∃ a ≤ A, w859874 T 𝔪 (φ / T i₀ ^ a) ∧ w859874 T 𝔪 (T i₀ ^ a / φ)
def w314115 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset (w455416 x)),
  IsTranscendenceBasis ℚ x → 0 ∉ Φ → ∃ (Ψ : Finset (w455416 x)) (𝒯 : Finset (Fin n → w455416 x)) (N e : ℕ), 0 ∉ Ψ ∧ Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
  (∀ t ∈ 𝒯, IsTranscendenceBasis ℚ (fun i => (t i : K)) ∧ (∀ i, t i ∈ Ψ) ∧ ∀ ψ ∈ Ψ, (N * ψ : K) ∈ w455416 fun i => (t i : K)) ∧
  ∀ (W : ValuationSubring ℂ) (p : w455416 x →+* W) (ϖ : W) (a : w455416 x → ℕ) (A E : ℕ), 0 < E → ϖ ≠ 0 → W.valuation ϖ < 1 →
    (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (p ψ) = W.valuation ϖ ^ (e * E * a ψ)) → IsUnit ((N * (e * E * A).factorial : ℕ) : W) →
    ∃ t ∈ 𝒯, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Option (Fin n) → L) (j : K →+* L) (q : w455416 T →+* W),
      IsTranscendenceBasis ℚ T → (∀ i, j (t i) = T none ^ (e * E * a (t i)) * T (some i)) → (∀ h, q ⟨T none, h⟩ = ϖ) →
      (∀ (b : w455416 x) h, q ⟨j b, h⟩ = p b) → let 𝔪 := (IsLocalRing.maximalIdeal W).comap q
      ∀ φ ∈ Φ, w859874 T 𝔪 (j φ / T none ^ (e * E * a φ)) ∧ w859874 T 𝔪 (T none ^ (e * E * a φ) / j φ) ∧
        ∀ O, w854281 T 𝔪 O → w265173 T O (IntermediateField.adjoin (v436134 T) {j φ})

def w117227 (k : IntermediateField ℚ ℂ) (S : Set ℂ) (B : ℝ) : Prop := ∃ d : ℕ, 0 < d ∧ d ≤ B ∧
  ∀ a ∈ S, a ∈ k ∧ IsIntegral ℤ (d * a) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ a‖ ≤ B
def w515110 {n : ℕ} (φ : Fin n → MvPowerSeries (Fin n) ℂ) (M : ℕ) : Set ℂ :=
  {a | ∃ i ν, ν.degree ≤ M ∧ a = MvPowerSeries.coeff ν (φ i)}
def w013658 : Prop := ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (φ z : Fin n → MvPowerSeries (Fin n) ℂ)
  (Λ : Fin n → ℂ) (c₀ : ℕ), (∀ M, w117227 k (w515110 φ M) (2 ^ (M + 2) ^ c₀)) → (∀ i, (φ i).constantCoeff = 0) →
  (∀ i, 2 ≤ (z i - MvPowerSeries.X i).order) → (∀ i, (z i).subst φ = Λ i • z i) →
  (∀ i (ν : Fin n →₀ ℕ), 2 ≤ ν.degree → ν.prod (fun j m => Λ j ^ m) ≠ Λ i) → ∃ c : ℕ,
    ∀ (ψ : Fin n → MvPowerSeries (Fin n) ℂ) (μ : Fin n → ℂ) (H M : ℕ), w117227 k (Set.range μ) (2 ^ H) →
      (∀ i, (ψ i).constantCoeff = 0) → (∀ i, (z i).subst ψ = μ i • z i) → w117227 k (w515110 ψ M) (2 ^ (M + H + 2) ^ c)
def w826153 : Prop := ∀ (n : ℕ) (φ : Fin n → MvPowerSeries (Fin n) ℂ) (k₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k₀],
  (∀ i, ∃ P : Polynomial (MvPolynomial (Fin n) k₀), P ≠ 0 ∧
    P.eval₂ (aeval (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) ℂ)).toRingHom (φ i) = 0) →
  ∃ (k : IntermediateField ℚ ℂ) (c : ℕ), FiniteDimensional ℚ k ∧ ∀ M, w117227 k (w515110 φ M) (2 ^ (M + 2) ^ c)
end w581521.N
