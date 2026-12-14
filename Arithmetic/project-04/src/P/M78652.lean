import P.M34407
import P.M77983

noncomputable section

namespace w439130.w705092.w374723
open MvPolynomial w439130.V.w618655

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def w556954 (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : ℚ, algebraMap ℚ K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def v511422 (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) : K := (Matrix.of fun i j => δ j (u i)).det

def w032380 {ι : Type} (O : ValuationSubring K) (t : ι → K) : Prop := (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def w352120 (O : ValuationSubring K) (strict : Prop) (D : Derivation ℚ K K) (g : K) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

abbrev ring (z : Fin n → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range z)

def w513250 (D : Fin n → Derivation ℚ K K) (z : Fin n → K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0

def w424561 (h : ℕ) (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop :=
  w032380 O z ∧ O.valuation (z i) < 1 ∧
    ∀ c : MvPolynomial (Fin n) ℤ, v992012 h c → ¬ X i ∣ c → O.valuation (aeval z c) = 1

def v464271 (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop := ∀ h, w424561 h O z i

def w492717 (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : K := W.eval₂ (aeval z).toRingHom y

def w153433 (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : Prop :=
  W.Monic ∧ w492717 z y W = 0 ∧ w492717 z y W.derivative ≠ 0 ∧ (gen fun o : Option (Fin n) => o.elim y z) = ⊤

def w678714 (g : ℕ) (z : Fin n → K) : Prop := AlgebraicIndependent ℚ z ∧ n ≤ g ∧
  ∃ s ≤ g, ∃ w : Fin s → K, (∀ l, w854558 g z (w l)) ∧ gen w = ⊤

def w292868 (g : ℕ) (z : Fin n → K) (D : Fin n → Derivation ℚ K K) (O O' : ValuationSubring K) : Prop :=
  w556954 n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, w854558 g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def w726879 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), w032380 O z → c ≠ 0 → v992012 h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), v992012 (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def w843843 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → v464271 O z i → w556954 n O

def w780792 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → w513250 D z → v464271 O z i → ∀ x,
    w352120 O True (z i • D i) x ∧ ∀ j, j ≠ i → w352120 O False (D j) x

def v215566 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → w153433 z y W → ∀ b,
    IsIntegral (ring z) b → w492717 z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def w739132 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (w513250 d u → ∀ i x, v511422 d (Function.update u i x) = d i x) ∧ (v511422 d u ≠ 0 → AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, w513250 D u ∧ ∀ u', v511422 d u' = v511422 D u' * v511422 d u)

def w728494 : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), w991101 T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ w440010 w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def w955944 : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), w440010 w x → (∀ i ∉ T, aeval w (ρ i) = 0) → w991101 T ρ x → w991101 T ρ w

variable (G : ℕ → ℕ)

def w242247 : Prop := ∀ (E : w198150) (g : ℕ), Fintype.card E.τ ≤ g →
  {f | w854558 g E.y f}.Finite ∧ {f | w854558 g E.y f}.ncard ≤ G g

def w196431 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), w678714 g z →
  AlgebraicIndependent ℚ z' → (∀ l, w854558 g z (z' l)) → w678714 (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (w854558 h z x → w854558 (G h) z' x) ∧ (w854558 h z' x → w854558 (G h) z x)

def v717933 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), w678714 g z →
  ∃ y W, w153433 z y W ∧ w596923 (G g) W ∧ w854558 (G g) z y

def v240138 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), w678714 g z → w513250 D z → w032380 O z → c ≠ 0 → w854558 g z c →
  O.valuation c < 1 → (∀ x ∈ O, w854558 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', w292868 g z D O O'

end w439130.w705092.w374723
