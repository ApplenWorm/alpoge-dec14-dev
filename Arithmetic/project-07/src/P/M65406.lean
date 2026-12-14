module
public import P.M78240
public import P.M84017
public import P.M09399

@[expose] public section

noncomputable section
namespace w439130.V.v502029
open NumberField Module w351061 Filter Polynomial w439130.V.w564828 w439130.V.w564828.v879065

def w185045 {n : ℕ} {F : Type} [Field F] (π : Fin n → Fin n) (y : Fin n → F) : Prop :=
  ∀ a, ∑ b ∈ Finset.univ.filter fun b => π b = a, y b = 0

def w795069 (m : ℕ) (x : ℂ) : Prop := ∀ (R : ℚ[X]) (q k : ℕ), q.Prime → ¬ q ∣ m →
  IsIntegral ℤ (aeval x R ^ (k + 1) / q) → IsIntegral ℤ (aeval x R / q)

structure v379691 {n : ℕ} (m : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (z : Fin (n + 1) → ℂ) : Prop where
  integral : IsIntegral ℤ (z 0)
  conjugate : ∀ x : ℂ, aeval x (minpoly ℚ (z 0)) = 0 ↔ ∃ b, z b = x
  fibre : w185045 π z
  ne : z 0 ≠ 0
  least : ∀ R : ℚ[X], IsIntegral ℤ (aeval (z 0) R) → (w185045 π fun b => aeval (z b) R) →
    ‖fun b => aeval (z b) R‖ < ‖z‖ → aeval (z 0) R = 0
  radical : w795069 m (z 0)

structure w558534 {n k : ℕ} (π : Fin (n + 1) → Fin (n + 1)) (δ c J : ℝ) (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ) : Prop where
  modulus : 0 < m ∧ (m : ℝ) ≤ Real.exp J
  minimal : ∀ j, v379691 m π (z j)
  size : ∀ j, ‖z j‖ ≤ Real.exp (c * J)
  close : ∀ j, ‖z (some j) - z none‖ ≤ Real.exp (-δ * J) * ‖z (some j)‖

def w325932 {k : ℕ} (ρ : ℕ → ℝ) (e : ℕ) (J : ℝ) (t : Fin k → ℂ) : Prop := ∀ P : MvPolynomial (Fin k) ℤ,
  P.totalDegree ≤ e → (∀ a, |(P.coeff a : ℝ)| ≤ Real.exp (ρ P.totalDegree * J)) → MvPolynomial.aeval t P = 0 → P = 0

def w574373 : Prop := ∀ k : ℕ, ∀ δ > (0 : ℝ), ∃ ρ : ℕ → ℝ, (∀ r, 0 < ρ r) ∧ ∀ e : ℕ, ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ T : Finset ℂ, Real.exp (δ * J) ≤ T.card → ∃ t : Fin k → ℂ, (∀ j, t j ∈ T) ∧ w325932 ρ e J t

def w703804 : Prop := ∀ (n r : ℕ) (s : ℝ), 0 < s → ∃ cell : (Fin n → ℂ) → Fin ((4 * r + 1) ^ (2 * n)),
  ∀ y y', ‖y‖ ≤ r * s → ‖y'‖ ≤ r * s → cell y = cell y' → ‖y - y'‖ < s

def w891221 : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁]
  (D : Derivation ℚ K K) (D₁ : Derivation ℚ K₁ K₁) (h : K[X]),
  (∀ f, D₁ (algebraMap K K₁ f) = algebraMap K K₁ (D f)) → Irreducible h →
    ∃ R : K[X], ∀ y : K₁, aeval y h = 0 → D₁ y = aeval y R

def w704514 : Prop := ∀ (K K₁ : Type) [Field K] [CharZero K] [Field K₁] [CharZero K₁] [Algebra K K₁] (s k : ℕ)
  (𝒯 : v298554 K K₁ s) (t : Fin k → K₁),
  (∀ P : MvPolynomial (Fin k) K, (∀ a, P.coeff a ∈ 𝒯.κ) → MvPolynomial.aeval t P = 0 → P = 0) →
    LinearIndependent K₁ fun j a => 𝒯.D a (t j)

def w709521 : Prop := ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (m q : ℕ) (x : F) (R : ℚ[X]),
  w795069 m (τ x) → q.Prime → ¬ q ∣ m → (∀ w : FinitePlace F, w (q : F) < 1 → w (q * aeval x R) < 1) →
    ∀ w : FinitePlace F, w (q : F) < 1 → w (aeval x R) ≤ 1

def w827987 : Prop := ∀ (Φ : Type) [Fintype Φ] (k m N : ℕ) (E : Finset Nat.Primes) (Λ : ℝ) (f : Φ → ℚ)
  (μ : Φ → Fin k → ℚ), 0 < m → 0 < N → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → w545283 E Λ f μ →
    ∃ cl : (Fin k → ℤ) →+ ZMod m, ∀ (F : Type) [Field F] [NumberField F] (τ : F →+* ℂ) (x : F) (R : Fin k → ℚ[X]),
      x ≠ 0 → IsIntegral ℤ x → w795069 m (τ x) →
      (w011663 N x (fun r => aeval x (R r) / x) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      (w011663 N (1 + x) (fun r => aeval x (R r) / (1 + x)) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
      ∀ v, cl v = 0 → IsIntegral ℤ (N * ∑ r, v r * aeval x (R r))

def v093109 : Prop := ∀ (n k N M : ℕ) (δ : ℝ), 0 < δ → 0 < N → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (F Φ : Type) [Field F] [NumberField F] [Fintype Φ] (τ : F →+* ℂ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ) (m : ℕ)
    (x : Option (Fin k) → Fin (n + 1) → F) (R : Fin k → Option (Fin k) → ℚ[X]) (E : Finset Nat.Primes) (f : Φ → ℚ)
    (μ : Φ → Fin k → ℚ), Fintype.card Φ ≤ M → (w558534 π δ c J m fun j b => τ (x j b)) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → w545283 E (δ * J / 8) f μ →
    (∀ r j, w185045 π fun b => aeval (x j b) (R r j)) →
    (∀ j b, (w011663 N (x j b) (fun r => aeval (x j b) (R r j) / x j b) (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) ∧
      (w011663 N (1 + x j b) (fun r => aeval (x j b) (R r j) / (1 + x j b)) (fun φ => (f φ : F))
        fun φ r => (μ φ r : F)) ∧
      ∃ ℓ : Fin k → F, (∀ r, aeval (x j b) (R r j) - aeval (x none b) (R r none) = (x j b - x none b) * ℓ r) ∧
        w011663 N (x j b - x none b) ℓ (fun φ => (f φ : F)) fun φ r => (μ φ r : F)) →
    (Matrix.of fun r j => aeval (x (some j) 0) (R r (some j))).det = 0

structure w517518 {n : ℕ} (k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ) : Type 1 where
  𝒮 : w192698
  F : ℕ → Type
  [field : ∀ i, Field (F i)]
  [numberField : ∀ i, NumberField (F i)]
  d : ℕ
  degree : ∀ i, finrank ℚ (F i) = d
  𝔸 : w946322 𝒮.U 𝒮.J F
  τ : ∀ i, F i →+* ℂ
  x : Option (Fin k) → Fin (n + 1) → 𝔸.L
  cluster : ∀ᶠ i in 𝒮.U, ∃ m, w558534 π δ c (𝒮.J i) m fun j b => τ i (𝔸.val i (x j b))
  w330534 : ∀ e, ∀ᶠ i in 𝒮.U, w325932 ρ e (𝒮.J i) fun j => τ i (𝔸.val i (x (some j) 0))

attribute [instance] w517518.field w517518.numberField

def w759674 : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ)
  (Z : w517518 k π δ c ρ) (j : Z.𝒮.𝔸.L →+* Z.𝔸.L), (∀ r, 0 < ρ r) →
  (∀ y, ∀ᶠ i in Z.𝒮.U, Z.𝔸.val i (j y) = (Z.𝒮.𝔸.val i y : ℚ)) → ∀ P : MvPolynomial (Fin k) Z.𝒮.𝔸.L,
    (∀ a, Z.𝒮.𝔸.v665907 (P.coeff a)) → MvPolynomial.eval₂ j (fun r => Z.x (some r) 0) P = 0 → P = 0

def w014174 : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ → (∀ r, 0 < ρ r) →
  3 + 3 * (n + 1) * δ ≤ k * δ → IsEmpty (w517518 k π δ c ρ)

def w504950 : Prop := ∀ (n k : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (δ c : ℝ) (ρ : ℕ → ℝ), 0 < δ →
  (∀ r, 0 < ρ r) → 3 + 3 * (n + 1) * δ ≤ k * δ → ∃ e : ℕ, ∀ J ≥ (e : ℝ), ∀ (m : ℕ)
    (z : Option (Fin k) → Fin (n + 1) → ℂ), w558534 π δ c J m z → ¬ w325932 ρ e J fun j => z (some j) 0

def w912359 : Prop := ∀ (n : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (c : ℝ), ∀ ε > (0 : ℝ), ∃ J₀ : ℝ, ∀ J ≥ J₀,
  ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, v379691 m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ) ≤ Real.exp (ε * J)

def w133421 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ) (x : K),
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → w795069 m (σ x)

def w361134 : Prop := ∀ n : ℕ, ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, w795069 m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, v379691 m π z ∧ ‖z‖ ≤ Real.exp (c * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def w474800 : Prop := w850248.w248227 → v786994.w306177 → w704514
def w529415 : Prop := w735649 → w709521 → w827987
def w579789 : Prop := w703804 → w827987 → v093109
def w963024 : Prop := v786994.w189488 → w759674
def w900151 : Prop := v786994.w189488 → v786994.w577268 → w753320 → w828372 → w068209 →
  w830295 → w891221 → w704514 → w759674 → v093109 → w014174
def w500279 : Prop := w188345 → w014174 → w504950
def w264756 : Prop := w703804 → w574373 → w504950 → w912359
def w882108 : Prop := w435419 → w361134
def w411380 : Prop := w133421 → w361134 → w912359 → w702762.w784930

theorem w202987 (dual : w850248.w248227) (expansion : v786994.w306177) (values : v786994.w189488)
    (points : v786994.w577268) (w210473 : w188345) (w363672 : w753320) (w719260 : w828372)
    (w310956 : w068209) (pole : w830295) (w683356 : w735649) (theta : w435419)
    (choice : w574373) (w378514 : w703804) (derivative : w891221) (radical : w709521)
    (discriminant : w133421) (rank : w474800) (w516077 : w529415)
    (w533420 : w579789) (w373745 : w963024) (sequence : w900151) (relation : w500279)
    (count : w264756) (generated : w882108) (core : w411380) : w702762.w784930 :=
  core discriminant (generated theta) (count w378514 choice (relation w210473 (sequence values points w363672 w719260
    w310956 pole derivative (rank dual expansion) (w373745 values) (w533420 w378514 (w516077 w683356 radical)))))

end w439130.V.v502029
