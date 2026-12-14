import P.M16617
import P.M34407

noncomputable section

open MvPolynomial NumberField Module w439130.V.w618655

namespace w439130.w705092.Cone

structure System where
  N : ℕ
  A : ℕ
  r : ℕ
  q : ℕ
  wt : Fin N → ℤ
  W : ℕ
  E : ℕ
  w739387 : Finset (Fin N)
  base : Fin r
  eqn : Fin q → MvPolynomial (Fin N) ℤ
  w333840 : Fin r → Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin A) ℤ
  δ : Fin r → Fin q → MvPolynomial (Fin N) ℤ

namespace System
variable (Q : System) {L : Type} [Field L]

def v074912 (s : ℕ) : Prop := 2 * Q.N + Q.A + Q.r + Q.q + Q.W + Q.E ≤ s ∧
  ∀ i, v992012 s (Q.eqn i) ∧ ∀ S, v992012 s (Q.w333840 S i) ∧ v992012 s (Q.δ S i)

def v563462 (μ : L) (x : Fin Q.N → L) (p : Fin Q.N) : L := μ ^ Q.wt p * x p

def pow (x : Fin Q.N → L) (p : Fin Q.N) : L := if 0 < Q.wt p then x p ^ (Q.W / (Q.wt p).toNat) else 0

def w884527 (x : Fin Q.N → L) : Prop := (∀ i, aeval x (Q.eqn i) = 0) ∧ ∃ l, aeval x (Q.δ Q.base l) ≠ 0

def w869807 (x : Fin Q.N → L) (S : Fin Q.r) (b : Fin Q.N ⊕ Fin Q.A → L) : Prop := ∀ i, aeval (Sum.elim x b) (Q.w333840 S i) = 0

def w382262 (x : Fin Q.N → L) : Set (Fin Q.r × (Fin Q.N → L)) := {z | ∃ b, Q.w869807 x z.1 (Sum.elim z.2 b)}

def v149832 (x : Fin Q.N → L) : Prop := ∀ (L' : Type) [Field L'] (ρ : L →+* L'), ∀ z ∈ Q.w382262 (ρ ∘ x),
  ∃ z' ∈ Q.w382262 x, z = (z'.1, ρ ∘ z'.2)

def w767388 (x : Fin Q.N → L) (O : ValuationSubring L) : Prop :=
  ∃ z ∈ Q.w382262 x, (∀ p, z.2 p ∈ O) ∧ ∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1

def w098372 (x : Fin Q.N → L) (O : ValuationSubring L) (a : L) : Prop :=
  ∀ z ∈ Q.w382262 x, ∃ p ∈ Q.w739387, O.valuation (a ^ Q.wt p) ≤ O.valuation (z.2 p)

def w652623 (x : Fin Q.N → L) (v : AbsoluteValue L ℝ) (a : L) : Prop :=
  a ≠ 0 ∧ ∃ z ∈ Q.w382262 x, ∀ p ∈ Q.w739387, v (z.2 p) ≤ v (a ^ Q.wt p)

structure v602443 : Prop where
  weights : 0 < Q.W ∧ (∀ p, Q.wt p ≠ 0 → Q.wt p ∣ Q.W) ∧ ∀ p ∈ Q.w739387, 0 < Q.wt p
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L), Q.w884527 x → (Q.base, x) ∈ Q.w382262 x ∧
    (∀ p, Q.wt p ≤ 0 → x p = 0 ∨ Q.wt p = 0 ∧ x p = 1) ∧ (∀ z ∈ Q.w382262 x, ∃ p ∈ Q.w739387, z.2 p ≠ 0) ∧
      ∀ μ ≠ (0 : L), Q.w884527 (Q.v563462 μ x) ∧ ∀ z ∈ Q.w382262 x, (z.1, Q.v563462 μ z.2) ∈ Q.w382262 (Q.v563462 μ x)
  w199536 : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) S b, Q.w884527 x → Q.w869807 x S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L, (∀ i, ∑ l, v l * aeval (Sum.elim x b) (pderiv (Sum.inr l) (Q.w333840 S i)) = 0) → v = 0
  unit : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.w884527 x →
    O.valuation (Q.W : L) = 1 → ∀ z ∈ Q.w382262 x, (∀ p, z.2 p ∈ O) → (∃ l, O.valuation (aeval z.2 (Q.δ z.1 l)) = 1) →
      (∃ p ∈ Q.w739387, O.valuation (z.2 p) = 1) ∧
        ∀ η : L, O.valuation η = 1 → ∃ l, O.valuation (aeval (Q.v563462 η z.2) (Q.δ z.1 l)) = 1
  below : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L) (O : ValuationSubring L), Q.w884527 x →
    (∀ c : ℚ, (c : L) ∈ O) → Q.w767388 x O → Q.w098372 x O 1

def v538031 (c : ℕ) : ℕ := Q.W * ((Q.N + 1) ^ (c + 1) * (c + 1)).factorial

def w738162 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (n c j k : ℕ) (x : Fin Q.N → K)
  (D : Basis (Fin n) K (Derivation ℚ K K)), 0 < n → Q.w884527 x → gen x = ⊤ → Q.v149832 (algebraMap K L ∘ x) →
  (Q.w382262 (algebraMap K L ∘ x)).encard ≤ c → ∃ f ≠ (0 : K), ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
    ∃ u : Fin n → K, (Q.w767388 (algebraMap K L ∘ x) O → ∀ i, O.valuation (algebraMap K L (u i)) = 1) ∧
      ∀ a, Q.w098372 (algebraMap K L ∘ x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (algebraMap K L (Q.pow x p)) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.v538031 c) * algebraMap K L (Q.pow x p ^ k * f)) ≤
          B ^ (n + 2) * O.valuation (algebraMap K L (w927390 D u)) ^ (j * Q.v538031 c + k * Q.E + 1)

def w085875 {F : Type} [Field F] [NumberField F] (x : Fin Q.N → F) (S : Set (FinitePlace F)) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] [IsGalois F E], Q.v149832 (algebraMap F E ∘ x) →
    ∀ v ∉ v746865.v834982 E S, v (Q.W : E) = 1 → ∃ μ ≠ (0 : F), ∃ z ∈ Q.w382262 (algebraMap F E ∘ Q.v563462 μ x),
      (∀ p, v (z.2 p) ≤ 1) ∧ (∃ l, v (aeval z.2 (Q.δ z.1 l)) = 1) ∧
        ∀ a ∈ IntermediateField.adjoin F (Set.range z.2), ∃ b : F, v a = v (algebraMap F E b)

def w834680 (r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (x : Fin Q.N → F) (S : Set (FinitePlace F)), Q.w884527 x → S.Finite → Q.w085875 x S →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (a : InfinitePlace E → E) (b : FinitePlace E → E),
      (∀ v, Q.w652623 (algebraMap F E ∘ x) v.1 (a v)) ∧ (∀ v, Q.w652623 (algebraMap F E ∘ x) v.1 (b v)) ∧
      {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
      ∑ v : InfinitePlace E, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace E, Real.log (v (b v)) ≤
        finrank F E * ((1 + ε) * (w563039 S + Real.log |(discr F : ℝ)|) + B)

end System

def w992774 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : System), Q.v074912 g → Q.v602443 → Q.w738162 → Q.w834680 g (1 / (g + 1)) (G g)

end w439130.w705092.Cone
