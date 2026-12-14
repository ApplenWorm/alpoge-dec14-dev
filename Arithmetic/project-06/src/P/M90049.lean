module
public import P.M66931

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w439130.w534333
open Fintype (card)

structure w945843 (a : ℕ) (G : ℕ → ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop where
  quot : ∀ (g : ℕ) (ι : Type) [Fintype ι] (w : ι → K) (x : K), card ι ≤ (a + 2) ^ 2 → (∀ l, w854558 g z (w l)) →
    w913216 g w x → w854558 (G g) z x
  base : ∀ (g : ℕ) (ι : Type) [Fintype ι] (y : ι → K) (x : K), AlgebraicIndependent ℚ y → (∀ l, w854558 g z (y l)) →
    w854558 g z x → IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x → w854558 (G g) y x
  det : ∀ (g : ℕ) (M : Matrix (Fin n) (Fin n) K), (∀ i j, w854558 g z (M i j)) → w854558 (G g) z M.det
  deriv : ∀ (g : ℕ) (D : Derivation ℚ K K) (x : K), (∀ i, w854558 g z (D (z i))) → w854558 g z x →
    w854558 (G g) z (D x)

structure w733139 (a : ℕ) (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  w609506 : ∀ b, (a + b + 2) ^ 4 ≤ G b
  w496484 : v074912.w353828 G
  field : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), IsTranscendenceBasis ℚ z → n ≤ a →
    w945843 a G z
  root : w805659.w210951 G
  height : w332159 G

def v155653 (a : ℕ) (G G' : ℕ → ℕ) : Prop := w733139 a G ∧ ∀ b, G^[99] b ≤ G' b

def w589514 (a g : ℕ) {K : Type} [Field K] [CharZero K] {n : ℕ} (z : Fin n → K) : Prop :=
  IsTranscendenceBasis ℚ z ∧ n ≤ a ∧ ∃ s ≤ a, ∃ w : Fin s → K, (∀ l, w854558 g z (w l)) ∧ gen w = ⊤

def w790775 (a : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  IsTranscendenceBasis ℚ (P.x ∘ T) ∧ P.n ≤ a ∧ P.M + 1 ≤ a

def w887255 {M ι : Type} [Field M] [CharZero M] (O : ValuationSubring M) (S : Set M) (ξ : ι → M)
    (R : Subalgebra ℚ M) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ S, s ∈ O → s ∈ R) ∧ ∀ D : Derivation ℚ M M, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
    (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ S, IsIntegral R (D s / s)

def w818372 (s : ℕ) {M : Type} [Field M] {n : ℕ} (t α : Fin n → M) : Prop :=
  ∀ i, w854558 s (fun j : Set.Iio i => t j) (α i)

def w242247 : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (g : ℕ) (y : τ → K), AlgebraicIndependent ℚ y →
  {f | w854558 g y f}.Finite ∧ {f | w854558 g y f}.ncard ≤ 2 ^ (g + 2) ^ (card τ + 3)

def w736518 : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (n s : ℕ) (t α : Fin n → M)
  (D : Fin n → Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → AlgebraicIndependent ℚ t → w513250 D t →
  w818372 s t α → w850248.w965591 D (t - α) ≠ 0 ∧ ∃ p : Fin n → MvPolynomial (Fin n) ℤ,
    (∀ i, v992012 (s * s + s) (p i)) ∧
      O.valuation (w850248.w965591 D (t - α)) ≤ O.valuation (w850248.w965591 D fun i => aeval t (p i))

variable (a : ℕ) (G : ℕ → ℕ)

def w196431 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), w589514 a g z →
  AlgebraicIndependent ℚ z' → (∀ l, w854558 g z (z' l)) → w589514 a (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (w854558 h z x → w854558 (G h) z' x) ∧ (w854558 h z' x → w854558 (G h) z x)

def v717933 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), w589514 a g z →
  ∃ y W, w153433 z y W ∧ w596923 (G g) W ∧ w854558 (G g) z y

def w580402 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), w589514 a g z → w513250 D z → w032380 O z → O.valuation (z i) < 1 →
  (∀ x ∈ O, w854558 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', w292868 g z D O O'

def v240138 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), w589514 a g z → w513250 D z → w032380 O z → c ≠ 0 → w854558 g z c →
  O.valuation c < 1 → (∀ x ∈ O, w854558 (G g) z x → ∀ j, D j x ∈ O) → ∃ O', w292868 g z D O O'

def w539101 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), w790775 a P T → w464824 g P T e t b → w032380 O t →
  w012146 g P T u → (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.w965591 u ^ e) ∨
    ∃ u', w012146 (G g) P T u' ∧ (∀ l, O.valuation (u' l) = 1) ∧
      O.valuation (P.w965591 u) < O.valuation (P.w965591 u')

def w583400 : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [Fintype γ] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M) (e : γ → Fin n) (ξ : ι → M) (R : Subalgebra ℚ M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t →
  n ≤ a → Function.Injective e → w887255 O {x | w913216 (G g) (t ∘ e) x} ξ R →
    ∃ R', w887255 O {x | w854558 g (t ∘ e) x} ξ R'

def w790875 : Prop := ∀ (M γ ι : Type) [Field M] [CharZero M] [IsAlgClosed M] [Fintype γ] (O : ValuationSubring M)
  (g : ℕ) (c : Option γ → M) (ξ : ι → M) (R : Subalgebra ℚ M), AlgebraicIndependent ℚ c →
  w887255 O {x | w854558 (G g) (c ∘ some) x} ξ R → ∃ α R', w854558 (G g) (c ∘ some) α ∧
    w887255 O {x | w913216 g c x} (fun o : Option ι => o.elim (c none - α) ξ) R'

def w056715 : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M) (n g : ℕ)
  (t : Fin n → M), (∀ q : ℚ, (q : M) ∈ O) → IsTranscendenceBasis ℚ t → n ≤ a →
    ∃ α R, w818372 (G g) t α ∧ w887255 O {x | w854558 g t x} (t - α) R

def w911223 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s n : ℕ} (t : Fin s → P.K)
    (b : Fin n → P.K) : Prop :=
  w260337 g P T ∧ w798481.w360299 P T ∧ e ≤ g ∧ (∀ j, w854558 g (P.x ∘ T) (t j)) ∧
    (∀ i, w854558 g (P.x ∘ T) (b i)) ∧ (∃ i, b i ≠ 0) ∧ ∀ O : ValuationSubring P.K, w556954 ℚ P.n O →
      w032380 O t → ∃ u i, 1 ≤ O.valuation (b i * P.w965591 u ^ e)

def w269328 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s n : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), w790775 a P T → w911223 g P T e t b → ∀ O : ValuationSubring P.K, w032380 O t →
    ∃ u i, w012146 (G g) P T u ∧ 1 ≤ O.valuation (b i * P.w965591 u ^ e)

def w269567 : Prop := ∀ a G G', v155653 a G G' → w196431 a G'
def w221525 : Prop := ∀ a G G', v155653 a G G' → v717933 a G'
def w413123 : Prop := w726879 → v668093 → w930170 → w353198 → w843843 → v761457 →
  w458701 → ∀ a G G', v155653 a G G' → v717933 a G → w580402 a G'
def w881213 : Prop := w726879 → w739132 → ∀ a G G', v155653 a G G' → w196431 a G → w580402 a G → v240138 a G'
def w694430 : Prop := w739132 → ∀ a G G', v155653 a G G' → w196431 a G → v240138 a G → w539101 a G'
def w983540 : Prop := (w329409.w683003 fun _ _ _ _ => True) → w242247 → ∀ a G G', v155653 a G G' →
  w583400 a G'
def w283610 : Prop := w242247 → ∀ a G G', v155653 a G G' → w790875 G'
def w755470 : Prop := ∀ a G G', w733139 a G → (∀ b, G^[2 * a + 1] b ≤ G' b) → w583400 a G → w790875 G →
  w056715 a G'
def w448993 : Prop := v651840.w995348 → w739132 → w604267.w651519 → w736518 → ∀ a G G', v155653 a G G' →
  w056715 a G → w269328 a G'

end w439130.w777336
