import P.M02339
import P.M78652

noncomputable section

namespace w439130.w705092.w374723
open MvPolynomial Module w439130.V w439130.V.w618655

structure w931289 (d : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  y : Fin (d + 2) → K
  T : Fin n → Fin (d + 2)
  D : Basis (Fin n) K (Derivation ℚ K K)
  injective : Function.Injective y
  zero : y 0 = 0
  one : y 1 = 1
  top : gen y = ⊤
  basis : IsTranscendenceBasis ℚ (y ∘ T)
  dual : w513250 D (y ∘ T)

attribute [instance] w931289.field w931289.charZero

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def v452669 (s : ℕ) (τ : Fin n → K) (O : ValuationSubring K) : Prop := ∃ z : Fin (n - 1) → K, w032380 O z ∧
  (∀ i, w854558 s τ (z i)) ∧ ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def w900403 (τ : Fin n → K) (l : Fin n) (O : ValuationSubring K) : Prop := v464271 O (Function.update τ l (τ l)⁻¹) l

abbrev v814383 {N : ℕ} (e : Fin N → K) : Submodule ℚ K := Submodule.span ℚ (Set.range e)
end

namespace w931289
variable {d : ℕ} (X : w931289 d)

abbrev τ : Fin X.n → X.K := X.y ∘ X.T
def w889322 (s : ℕ) {N : ℕ} (e : Fin N → X.K) : Prop := N ≤ s ∧ ∀ i, w854558 s X.τ (e i)
def w767388 (O : ValuationSubring X.K) : Prop := w032380 O X.y ∧ ∀ a b, a ≠ b → O.valuation (X.y a - X.y b) = 1
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin X.n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (w927390 X.D u) ^ m
def w611105 (m : ℕ) (f : X.K) : Prop := ∀ O, w556954 X.n O → ∃ u, X.Le O m f u
def w232148 (m : ℕ) (f : X.K) : Prop :=
  ∀ O, w556954 X.n O → ∃ u, (X.w767388 O → ∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def w678504 (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ 1 ≤ O.valuation (π ^ L * w927390 X.D u))
def w181039 (L m j : ℕ) (f : X.K) : Prop := (∀ a, X.w611105 m (X.y a ^ j * f)) ∧ ∀ O, X.w767388 O → X.w678504 O L m f
def w948751 (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, v452669 s X.τ O ∧ w854558 s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end w931289

def w349269 : Prop := ∀ (d : ℕ) (X : w931289 d) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin X.n) ℚ, Prime q → w032380 O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin X.n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      w556954 X.n O ∧ ∀ u, aeval X.τ q * w927390 X.D u ∈ O) ∧
  ∀ l, w900403 X.τ l O → w556954 X.n O ∧ ∀ u, w927390 X.D u ∈ O

def w823705 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (u : Fin n → K)
  (D : Fin n → Derivation ℚ K K), AlgebraicIndependent ℚ u → w513250 D u → w032380 O u → (∀ j, ∀ x ∈ O, D j x ∈ O) →
    ∃ I : Fin (n - 1) → Fin n, ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval (u ∘ I) P) = 1

def w545283 : Prop := ∀ (d : ℕ) (X : w931289 d) (O : ValuationSubring X.K) (π : X.K), w556954 X.n O → π ≠ 0 →
  O.valuation π < 1 → ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * w927390 X.D u) u₀

def v499093 : Prop := ∀ (d L m j : ℕ) (X : w931289 d) (b : X.K) (Δ : MvPolynomial (Fin (d + 2)) ℤ), X.w181039 L m (j + 1) b →
  Δ.totalDegree ≤ L → aeval X.y Δ * b ∈ Algebra.adjoin ℚ (Set.range X.y) →
    ∀ a, X.w232148 (m * L) (X.y a ^ (j * L) * (b ^ L * aeval X.y Δ))

variable (G : ℕ → ℕ)

def w223174 : Prop := ∀ (g d : ℕ) (X : w931289 d), X.w889322 g X.y → ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  v992012 (G g) H ∧ ∀ O : ValuationSubring X.K, w032380 O X.τ → O.valuation (aeval X.τ H) = 1 →
    X.w767388 O ∧ ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O

def v269328 : Prop := ∀ (g d : ℕ) (X : w931289 d), X.w889322 g X.y → ∃ H : MvPolynomial (Fin X.n) ℤ, H ≠ 0 ∧
  v992012 (G g) H ∧ ∀ m f, X.w232148 m f → IsIntegral (ring X.τ) (aeval X.τ H ^ m * f)

def w624018 : Prop := ∀ (g d : ℕ) (X : w931289 d), X.w889322 g X.y → ∃ (N : ℕ) (e : Fin N → X.K), X.w889322 (G g) e ∧
  ∀ x, IsIntegral (ring X.τ) x → (∀ l O, w900403 X.τ l O → x / X.τ l ^ g ∈ O) → x ∈ v814383 e

def w381844 : Prop := ∀ (g d m : ℕ) (X : w931289 d), X.w889322 g X.y → m ≤ g → ∃ (N : ℕ) (e : Fin N → X.K),
  X.w889322 (G g) e ∧ ∀ f, X.w232148 m f → f ∈ v814383 e

def w215732 : Prop := ∀ (s d m N : ℕ) (X : w931289 d) (e : Fin N → X.K), X.w889322 s X.y → X.w889322 s e → m ≤ s →
  ∀ f ∈ v814383 e, X.w611105 m f → ∀ O : ValuationSubring X.K, (∀ q : ℚ, (q : X.K) ∈ O) → ∃ u, X.w889322 (G s) u ∧ X.Le O m f u

def w531063 : Prop := ∀ (s d N : ℕ) (X : w931289 d) (w : Fin N → X.K) (φ : X.K) (O : ValuationSubring X.K),
  X.w889322 s X.y → X.w889322 s w → (∀ i, X.τ i ∈ gen w) → w032380 O w → φ ∉ O → ∃ O', v452669 (G s) X.τ O' ∧ w032380 O' w ∧ φ ∉ O'

def v468098 : Prop := ∀ (s d N : ℕ) (X : w931289 d) (φ : Fin N → X.K) (O : ValuationSubring X.K), X.w889322 s X.y → X.w889322 s φ →
  v452669 s X.τ O → (∃ l, φ l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
    ∀ c : Fin N → ℚ, ∑ i, c i • φ i ∈ O → ∑ i, c i * a i = 0

def w765865 : Prop := ∀ (s d m N : ℕ) (X : w931289 d) (e : Fin N → X.K) (b : X.K), X.w889322 s X.y → X.w889322 s e → m ≤ s →
  ¬ X.w611105 m b → X.w948751 (G s) b {f | f ∈ v814383 e ∧ X.w611105 m f}

def v559251 : Prop := ∀ (s d m : ℕ) (X : w931289 d) (b : X.K) (O : ValuationSubring X.K) (u : Fin X.n → X.K), X.w889322 s X.y →
  m ≤ s → w854558 s X.τ b → X.w767388 O → X.w889322 s u → (∀ i, O.valuation (u i) = 1) → w927390 X.D u ≠ 0 →
  X.Le O m b u ∨ (∃ u', X.w889322 (G s) u' ∧ (∀ i, O.valuation (u' i) = 1) ∧
    O.valuation (w927390 X.D u) < O.valuation (w927390 X.D u')) ∨ X.w948751 (G s) b {f | X.w232148 m f}

def w003004 : Prop := ∀ (s d L m : ℕ) (X : w931289 d) (b : X.K) (O : ValuationSubring X.K), X.w889322 s X.y → 0 < L →
  L ≤ s → m ≤ s → w854558 s X.τ b → X.w767388 O → X.w678504 O L m b ∨ X.w948751 (G s) b {f | X.w232148 m f}

def v155653 : Prop := ∀ (s d L m j N : ℕ) (X : w931289 d) (e : Fin (N + 1) → X.K), X.w889322 s X.y → X.w889322 s e → 0 < L →
  L + m + j ≤ s → (∃ l, ¬ X.w181039 L m j (e l)) → ∃ e' : Fin N → X.K, X.w889322 (G s) e' ∧ (∀ i, e' i ∈ v814383 e) ∧
    ∀ f ∈ v814383 e, (∀ a, X.w232148 m (X.y a ^ j * f)) → f ∈ v814383 e'

def v472481 : Prop := ∀ (s d L m j N : ℕ) (X : w931289 d) (e : Fin N → X.K), X.w889322 s X.y → X.w889322 s e → 0 < L →
  L + m + j ≤ s → ∀ f ∈ v814383 e, f ≠ 0 → (∀ a, X.w232148 m (X.y a ^ j * f)) →
    ∃ b ∈ v814383 e, b ≠ 0 ∧ w854558 (G s) X.τ b ∧ X.w181039 L m j b

def w721346 : Prop := ∀ (g d : ℕ) (X : w931289 d), X.w889322 g X.y → ∃ (m j : ℕ) (f : X.K), 0 < m ∧ m + j ≤ G g ∧
  g * m ≤ (g + 1) * j ∧ f ≠ 0 ∧ w854558 (G g) X.τ f ∧ ∀ a, X.w232148 m (X.y a ^ j * f)

def w210280 : Prop := w843843 → w780792 → w739132 → w349269
def w834440 : Prop := w726879 → w823705
def w975987 : Prop := w780792 → w850248.w248227 → w850248.w469660 → w545283
def w775232 : Prop := w545283 → v499093
def w985275 : Prop := v215566 → ∀ G G', Lift G G' → v074912.v602443 G → v717933 G → w223174 G'
def w831906 : Prop := w850248.w657585 → w349269 → ∀ G, w223174 G → v269328 G
def w620345 : Prop := w850248.w657585 → ∀ G G', Lift G G' → v074912.v602443 G → v717933 G → w624018 G'
def w516454 : Prop := w349269 → ∀ G G', Lift G G' → v074912.v602443 G → v269328 G → w624018 G → w381844 G'
def w214609 : Prop := w850248.w657585 → ∀ G, v074912.w068381 G → w531063 G
def w574815 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → v468098 G'
def w670883 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w242247 G → w215732 G → w531063 G → w765865 G'
def w863332 : Prop := w739132 → w823705 → ∀ G G', Lift G G' → v074912.v602443 G → w196431 G → v240138 G → v559251 G'
def w074221 : Prop := ∀ G G', v383889 1 G G' → v559251 G → w003004 G'
def w946554 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → v468098 G → w765865 G → w003004 G → v155653 G'
def w833459 : Prop := ∀ G G', v383889 1 G G' → v155653 G → v472481 G'
def w269050 : Prop := w079098 → v499093 → ∀ G G', Lift G G' → v074912.v602443 G → w381844 G → v472481 G → w721346 G'

end w439130.w705092.w374723
