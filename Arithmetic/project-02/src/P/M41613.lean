module
public import P.M30898

@[expose] public section

noncomputable section
namespace w439130.w534333
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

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
  w556954 ℚ n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, w854558 g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def w991617 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  (∀ g, w678714 g z → IsTranscendenceBasis ℚ z) ∧ (IsTranscendenceBasis ℚ z → ∀ x, ∃ h, w854558 h z x)

def w726879 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), w032380 O z → c ≠ 0 → v992012 h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), v992012 (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def v668093 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → w424561 h O z i → w854558 h z a → a ∈ O →
    ∃ b, IsIntegral (ring z) b ∧ IsIntegral (ring z) (b * a) ∧ O.valuation b = 1

def w930170 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (i : Fin n) (a : K), AlgebraicIndependent ℚ z → w424561 h O z i → w854558 h z a → a ≠ 0 →
    (a ∈ O → z i ^ h / a ∈ O) ∧
      (O.valuation a < 1 → ∃ e c : ℕ, 0 < e ∧ 0 < c ∧ O.valuation a ^ e = O.valuation (z i) ^ c)

def w353198 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K) (i : Fin n),
  AlgebraicIndependent ℚ z → w032380 O z → O.valuation (z i) < 1 → ∃ O' : ValuationSubring K, v464271 O' z i ∧
    ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1

def w843843 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → v464271 O z i → w556954 ℚ n O

def w780792 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → w513250 D z → v464271 O z i → ∀ x,
    v651840.w352120 O True (z i • D i) x ∧ ∀ j, j ≠ i → v651840.w352120 O False (D j) x

def v215566 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → w153433 z y W → ∀ b,
    IsIntegral (ring z) b → w492717 z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def v761457 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n N : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)),
  IsTranscendenceBasis ℚ z → w513250 D z → v464271 O z i → w153433 z y W →
  z i ^ N / w492717 z y W.derivative ∈ O → (∀ k ≤ N + 1, (D i)^[k] y ∈ O) → ∀ j, ∀ x ∈ O, D j x ∈ O

def w458701 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n g k : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)), w513250 D z →
  w153433 z y W → w596923 g W →
    w913216 (30 * (g + k + 1) ^ 3) (fun o : Option (Fin n) => o.elim y z) ((D i)^[k] y) ∧
      w913216 (4 * g) (fun o : Option (Fin n) => o.elim y z) (w492717 z y W.derivative)

def w739132 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (w513250 d u → ∀ i x, v511422 d (Function.update u i x) = d i x) ∧ (v511422 d u ≠ 0 → AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, w513250 D u ∧ ∀ u', v511422 d u' = v511422 D u' * v511422 d u)

variable (G : ℕ → ℕ)

def w196431 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), w678714 g z →
  AlgebraicIndependent ℚ z' → (∀ l, w854558 g z (z' l)) → w678714 (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (w854558 h z x → w854558 (G h) z' x) ∧ (w854558 h z' x → w854558 (G h) z x)

def v717933 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), w678714 g z →
  ∃ y W, w153433 z y W ∧ w596923 (G g) W ∧ w854558 (G g) z y

def w580402 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), w678714 g z → w513250 D z → w032380 O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, w854558 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', w292868 g z D O O'

def v240138 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), w678714 g z → w513250 D z → w032380 O z → c ≠ 0 → w854558 g z c →
  O.valuation c < 1 → (∀ x ∈ O, w854558 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', w292868 g z D O O'

def w524039 : Prop := v651840.w089210 → v651840.w995348 → w780792
def w899844 : Prop := w991617 → v668093 → w930170 → w780792 → v215566 → v761457
def w269567 : Prop := w991617 → ∀ G G', Lift G G' → v074912.v602443 G → w196431 G'
def w221525 : Prop := w991617 → w866641 → ∀ G G', Lift G G' → v074912.v602443 G → Field.w352047 G →
  v717933 G'
def w413123 : Prop := w991617 → w726879 → v668093 → w930170 → w353198 → w843843 → v761457 →
  w458701 → ∀ G G', Lift G G' → v074912.v602443 G → v717933 G → w580402 G'
def w881213 : Prop := w726879 → w739132 → ∀ G G', Lift G G' → v074912.v602443 G → w196431 G → w580402 G →
  v240138 G'

end w439130.w534333
