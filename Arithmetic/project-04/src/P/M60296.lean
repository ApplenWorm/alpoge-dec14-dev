import P.M24717
import P.M73450

set_option autoImplicit false
noncomputable section
namespace w259781
open MvPolynomial IntermediateField E291425 w803620 GT Set

section w395860
variable (k E : Type) [Field k] [Field E] [Algebra k E] {Ω R ι α : Type} [Field Ω] [Field R] [Algebra Ω R] {n : ℕ}
def w236986 : ℕ :=
  sInf {g | ∀ D : w877358 k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : w877358 k E), v.w961495 (f i) (-D v)}
variable {E}
def w300491 (Λ : Type) [CommRing Λ] [Algebra Λ R] [Algebra Λ E] (G : Finset R) (p : R → E) : Prop :=
  ∃ φ : Algebra.adjoin Λ (G : Set R) →ₐ[Λ] E, ∀ a, φ a = p a
def w932892 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] (J : Set ι) (w : Valuation E Γ) (x : ι → E) : Prop := ∃ j ∈ J, ∀ i, w (x i) ≤ w (x j)
def v655071 (J : Set ι) (y : ι → E) : ℕ := {v : w877358 k E | ¬ w932892 J v.val y}.ncard
def w067722 (z : Fin n → R) (D : Fin n → Derivation Ω R R) : Prop :=
  (⊤ : IntermediateField Ω R).FG ∧ IsTranscendenceBasis Ω z ∧ (Matrix.of fun i j => D i (z j)) = 1
def v795747 (D : Fin n → Derivation Ω R R) (J : Set ι) (x : ι → R) (m : ℕ) (a : α → R) (f : R) : Prop :=
  ∀ O : ValuationSubring R, IsDiscreteValuationRing O → (∀ c : Ω, algebraMap Ω R c ∈ O) → ∃ (l : α) (u : Fin n → R),
    (w932892 J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation f ≤ O.valuation (a l * (Matrix.of fun i j => D i (u j) / u j).det ^ m)
variable (Ω) in
def w074876 (J : Set ι) (x : ι → R) : Prop := ∃ (n : ℕ) (z : Fin n → R) (D : Fin n → Derivation Ω R R) (m : ℕ) (g : R),
  w067722 z D ∧ 0 < m ∧ g ≠ 0 ∧ v795747 D J x m ![1] g ∧ ∀ i, v795747 D J x m ![1] (g * z i)
variable (R) in
def w897473 [Algebra k R] (q : ℕ → ∀ (E : Type) [Field E] [Algebra k E], (R → E) → Prop) : Prop :=
  ∃ (G : Finset R) (C : ℕ), ∀ (E : Type) [Field E] [Algebra k E] [w030724 k E] (p : R → E), w300491 k G p → q C E p
end w395860

def w206550 (q : ∀ (k Ω R ι β : Type) [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] [Fintype ι] [Fintype β], Set ι → (ι → R) → (β → R) → Prop) : Prop :=
  w988133 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
    (∃ j ∈ J, x j ≠ 0) → Algebra.IsAlgebraic (adjoin k (range b)) Ω → q k Ω R ι β J x (algebraMap Ω R ∘ b)

def w487073 : Prop := w206550 fun k Ω R _ _ _ _ _ _ _ _ _ J x b => Algebra.IsAlgebraic (adjoin Ω {c | ∃ i j, c = x i / x j}) R →
  ∀ n z (D : Fin n → Derivation Ω R R), w067722 z D → ∀ m > 0, ∀ (r s : ℕ) (a : Fin r → R) (f : Fin s → R), a ≠ 0 → (∀ i, v795747 D J x m a (f i)) → ∀ ε > (0 : ℝ),
    w897473 k R fun C E _ _ p => (ht k (p ∘ f) : ℝ) ≤ m * v655071 k J (p ∘ x) + ht k (p ∘ a) + ε * ht k (p ∘ x) + (C * (w236986 k E + ∑ i, v957260 k (p (b i))) : ℕ)
def w610495 : Prop := w206550 fun k Ω R _ _ _ _ _ _ _ _ _ J x b => w074876 Ω J x →
  w897473 k R fun C E _ _ p => ht k (p ∘ x) ≤ (C * (2 * w236986 k E + v655071 k J (p ∘ x) - 2 + ∑ i, v957260 k (p (b i))) : ℕ)
def w772194 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N δ : ℕ), ∃ B : ℕ, ∀ X : Set (Fin N → k), v893965.v468098 δ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → w909576 k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [w030724 k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, v957260 k (y i) ≤ B * (w236986 k E - 1)
def v794786 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ) (F : MvPolynomial (Fin N) k), F.IsHomogeneous d →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → ∀ ε > (0 : ℝ), ∃ (P : MvPolynomial (Fin N) k) (C : ℕ), P ≠ 0 ∧
    ∀ (E : Type) [Field E] [Algebra k E] [w030724 k E] (y : Fin N → E), aeval y P ≠ 0 →
      (d - N - ε) * ht k y ≤ {v : w877358 k E | d * v.w723818 y < v.v121985 (aeval y F)}.ncard + C * w236986 k E

def w610358 : Prop := w988133 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → (⊤ : IntermediateField k Ω).FG → w909576 Ω R →
  (∀ G : Finset R, ∃ p : R → Ω, w300491 Ω G p) → ∃ K : IntermediateField k R, w909576 k K ∧ adjoin Ω (K : Set R) = ⊤ ∧
    Algebra.trdeg Ω R = Algebra.trdeg k K ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, w300491 Ω G p → p a ∈ range (algebraMap k Ω)
def v173904 : Prop := (∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [w030724 k E], w344779 k E = 2 - 2 * w236986 k E) ∧
  ∀ (Ω R ι : Type) [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R] [Fintype ι] [Nonempty ι] (x : ι → R), w074876 Ω univ x ↔ w909576 Ω R

def v690086 : Prop := w487073 ∧ w610495 ∧ w772194 ∧ v794786 ∧ w610358 ∧ v173904

end w259781
