module
public import P.M38282
public import P.M27145
public import P.M06487

@[expose] public section

noncomputable section
namespace w387988.w295499
open NumberField IsDedekindDomain Module Real w351061 IntermediateField
open w387988.w897473 w387988.w113691

def w974352 : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), w377823 S → N < S.encard →
  ∃ T ⊆ S, (S \ T).encard ≤ 4 ∧ (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T)

def w505545 : Prop := ∃ N : ℕ, ∀ S : Set (EuclideanSpace ℝ (Fin 2)), w377823 S →
  (∀ T ⊆ S, T.encard = 3 → ¬ Collinear ℝ T) → (∀ T ⊆ S, T.encard = 4 → ¬ EuclideanGeometry.Cospherical T) →
    S.encard ≤ N

def v918386 : Prop := w659881 w782069 → w282977 → w301606 → w974352 ∧ w505545

section Defs
variable {K : Type} [Field K] [NumberField K]

def w661919 (σ : K ≃ₐ[ℚ] K) (S : Set K) : Prop := ∀ z ∈ S, ∀ w ∈ S, ∃ q : ℚ, (z - w) * σ (z - w) = (q : K) ^ 2

def w895957 (σ : K ≃ₐ[ℚ] K) (S : Set K) (B : ℕ) : Prop := ∀ a b c d : K, (a, b, c, d) ≠ (0, 0, 0, 0) →
  {z ∈ S | a * z * σ z + b * z + c * σ z + d = 0}.encard ≤ B

def v629579 (a b c z : K) : K := (a - c) * (z - b) / ((a - b) * (z - c))

def v296260 {N : ℕ} (e e' : Fin N → K) (Q : HeightOneSpectrum (𝓞 K) → Prop) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : w319818 e v ∧ w319818 e' v ∧ Q v), log (Ideal.absNorm v.asIdeal)) /
    finrank ℚ K

def w481695 {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ := w063121 (w393548 e x) -
  v296260 e e' fun v => 1 < v.valuation K x ∨ ∃ a, v.valuation K (x - e a) < 1

def w489620 {N : ℕ} (e e' : Fin N → K) (x : K) : ℝ :=
  v296260 e e' fun v => ∃ a, v.valuation K (x - e a) = WithZero.exp (-1 : ℤ)
end Defs

def w732534 : Prop := ∀ B, ∃ N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → σ ≠ 1 → w661919 σ S → w895957 σ S B → S.encard ≤ N

def w348369 : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K) (a b c : K),
  a ≠ b → a ≠ c → b ≠ c → Set.InjOn (v629579 a b c) {c}ᶜ ∧
    (∀ z, z ≠ c → ht z ≤ ht (v629579 a b c z) + C * (1 + ht a + ht b + ht c)) ∧
    (∀ a' b' c' z, a' ≠ c → b' ≠ c → c' ≠ c → z ≠ c →
      v629579 (v629579 a b c a') (v629579 a b c b') (v629579 a b c c') (v629579 a b c z) = v629579 a' b' c' z) ∧
    (a ∈ S → b ∈ S → c ∈ S → w661919 σ S → w661919 σ (v629579 a b c '' (S \ {c}))) ∧
    ∀ B, w895957 σ S B → w895957 σ (v629579 a b c '' (S \ {c})) B

def w892622 : Prop := ∃ C : ℝ, ∀ (a M : ℕ), 4 * M ≤ (a + 1) ^ 2 → ∃ C' : ℝ, ∀ (K : Type) [Field K] [NumberField K]
  (σ : K ≃ₐ[ℚ] K) (e : Fin M → K) (J : ℝ), finrank ℚ K = 2 → 0 ≤ J → (∀ i, ht (e i) ≤ J) →
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ a) ∧ (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) ∧
      ∀ z : K, ht (MvPolynomial.aeval ![z, σ z] P) ≤ C * a * (ht z + J) + C'

def w486105 : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (M : ℕ) (e : Fin M → K) (z : K)
  (P : MvPolynomial (Fin 2) ℤ), (∀ i, IsSquare ((z - e i) * σ (z - e i))) →
    (∀ i, MvPolynomial.aeval ![e i, σ (e i)] P = 0) → MvPolynomial.aeval ![z, σ z] P ≠ 0 →
      w489620 e (σ ∘ e) z ≤ ht (MvPolynomial.aeval ![z, σ z] P) + ht z

def w020434 : Prop := ∀ (K : Type) [Field K] [NumberField K] (M : ℕ) (e e' : Fin M → K) (x : K), 6 ≤ M →
  w757361 e → (∀ a, x ≠ e a) → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ht (v629579 (e a) (e b) (e c) x) ≤ w481695 e e' x + 3 * w489620 e e' x / M + log 2

def w893847 : Prop := ∀ (M d : ℕ), ∀ η > (0 : ℝ), ∃ (R : ℕ) (C : ℝ), ∀ (K : Type) [Field K] [NumberField K]
  (e e' : Fin M → K) (T : Set K), finrank ℚ K = d → w757361 e → w757361 e' → R < T.encard →
    ∃ x ∈ T, (∀ a, x ≠ e a) ∧
      w481695 e e' x ≤ η * (ht x + w616154 e + w616154 e' + log |(discr K : ℝ)|) + C

def w721538 : Prop := ∀ B, ∃ n N : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) (S : Set K),
  finrank ℚ K = 2 → w661919 σ S → w895957 σ S B → N < S.encard →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ (∀ i, P.degreeOf i ≤ n) ∧
      {z ∈ v629579 a b c '' (S \ {c}) | MvPolynomial.aeval ![z, σ z] P ≠ 0}.encard ≤ N

def w169889 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (G : Polynomial (Polynomial k)) (t y : K)
  (a b : k), w887255 G t y → G.evalEval a b = 0 → G.derivative.evalEval a b ≠ 0 →
    ∃ (φ : K →ₐ[k] LaurentSeries k) (s : PowerSeries k), PowerSeries.constantCoeff s = b ∧ φ y = (s : LaurentSeries k) ∧
      φ t = ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k)

def w060531 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (A : Finset k),
  w030724 k K → Transcendental k t → 2 * finrank k⟮t⟯ K < A.card →
    (∀ c ∈ A, ∃ (O : ValuationSubring K) (y : K), (∀ x : k, algebraMap k K x ∈ O) ∧ O.valuation y < 1 ∧
      O.valuation (t - algebraMap k K c) < O.valuation y) → 2 ≤ w236986 k K

def w064171 : Prop := ∀ n, ∃ c : ℕ, ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Field E]
  [Algebra k E] [Algebra K E] [IsScalarTower k K E] (G φ : Polynomial (Polynomial k)) (t y : K) (r : E),
    w887255 G t y → w027929 G n → w027929 φ n → w030724 k E → K⟮r⟯ = ⊤ →
      r ^ 2 = algebraMap K E (φ.eval₂ (Polynomial.aeval t : Polynomial k →ₐ[k] K).toRingHom y) → w236986 k E ≤ c

def w775590 : Prop := ∀ n d, ∃ N : ℕ, ∀ (F : Type) [Field F] [NumberField F] (G : Polynomial (Polynomial F))
  (T : Set (F × F)), finrank ℚ F = d → Irreducible G → 2 ≤ G.natDegree → w027929 G n →
    (∀ p ∈ T, G.evalEval p.1 p.2 = 0) → (∀ p ∈ T, ∀ q ∈ T, IsSquare ((p.1 - q.1) * (p.2 - q.2))) → T.encard ≤ N

def w007953 : Prop := ∃ B : ℕ, ∀ S T : Set (EuclideanSpace ℝ (Fin 2)), w377823 S → T ⊆ S → B < T.encard →
  (Collinear ℝ T ∨ EuclideanGeometry.Cospherical T) →
    ∃ T' ⊆ S, (S \ T').encard ≤ 4 ∧ (Collinear ℝ T' ∨ EuclideanGeometry.Cospherical T')

def w999548 : Prop := w606860 → w020434
def w820984 : Prop := w659881 w782069 → w896416 → w893847
def w729678 : Prop := w348369 → w892622 → w486105 → w020434 → w893847 →
  w439130.w759970.v647082 → w439130.w759970.v286976 → w721538
def w760080 : Prop := w861408 → w187995 → w389901 → w060531
def w930171 : Prop := w187995 → w064171
def w285944 : Prop := w169889 → w060531 → w064171 → w301606 → w775590
def w219616 : Prop := w348369 → w721538 → w775590 → w732534
def w815647 : Prop := w282977 → w007953
def w943550 : Prop := w545559 → w964185 → w732534 → w007953 → w974352
def w943491 : Prop := w974352 → w505545

end w387988.w295499
