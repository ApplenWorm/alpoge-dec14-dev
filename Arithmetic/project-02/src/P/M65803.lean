import P.M88061
import P.M27564
import P.M35625

noncomputable section

open Module w439130.V.w618655

namespace w439130.w705092.Cone
open v746865
open w772194 (w142498 w685947)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

structure v056680 (K : Type) where
  len : ℕ
  w : Fin 5 → Fin len → K
  m : ℕ

namespace v056680
variable (P : v056680 K) {R : Subalgebra k K}

def v456095 (i : Fin 5) (φ : w703009 R) : ℝ := Real.log (w142498 (φ.v821038 (P.w i)))
def ψ : w703009 R → ℝ := (P.m : ℝ)⁻¹ • (P.v456095 0 - P.v456095 1)
def θ : w703009 R → ℝ := P.v456095 2 - P.v456095 3

variable (k) in
def w519727 (E : ℕ) : Prop := 0 < P.m ∧ (∀ i, ∃ l, P.w i l ≠ 0) ∧ (∀ l, w685947 k (P.w 2) (P.w 3 l)) ∧
  ∀ (n : ℕ) (ξ : Fin n → K), ∃ T : Finset K, ∀ (D : Fin n → Derivation k K K) (R : Subalgebra k K) (U : w166840 (w703009 R) n),
    w126579 U ξ D → IsTranscendenceBasis k ξ → (∀ a ∈ T, a ∈ R) → (∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R) →
      (∃ A : v298554 (w703009 R), A.v225917 U P.ψ ∧ A.w768802 U P.θ) ∧ U.v722125 P.θ ∧
        ∀ ε > (0 : ℝ), U.w618655 ((E : ℝ) • P.ψ - P.v456095 4 + ε • U.α)

end v056680

def w873987 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n E j e : ℕ) (P : v056680 K)
  (D : Basis (Fin n) K (Derivation k K K)), 0 < n → FiniteDimensional (IntermediateField.adjoin k (Set.range (P.w 4))) K →
  P.w519727 k E → ∃ f ≠ (0 : K), ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
    ((∃ l', ∀ l, O.valuation (P.w 2 l) ≤ O.valuation (P.w 3 l')) → ∀ i, O.valuation (u i) = 1) ∧
      ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l', O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤
        O.valuation (P.w 1 l') ^ j * B ^ (n + 2) * O.valuation (w927390 D u) ^ (j * P.m + e * E + 1)

def System.w834283 (Q : System) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.w884527 x → gen x = ⊤ → Q.v149832 (algebraMap K L ∘ x) →
  (Q.w382262 (algebraMap K L ∘ x)).encard ≤ c → ∃ P : v056680 K, P.m ∣ Q.v538031 c ∧ P.w519727 ℚ Q.E ∧
    insert 0 (Set.range (P.w 4)) = insert 0 (Set.range (Q.pow x)) ∧ ∀ O : ValuationSubring L, (∀ a : ℚ, (a : L) ∈ O) →
      (∀ a, Q.w098372 (algebraMap K L ∘ x) O a → ∀ l', ∃ l,
        O.valuation (a ^ P.m * algebraMap K L (P.w 1 l')) ≤ O.valuation (algebraMap K L (P.w 0 l))) ∧
      (Q.w767388 (algebraMap K L ∘ x) O → ∃ l', ∀ l,
        O.valuation (algebraMap K L (P.w 2 l)) ≤ O.valuation (algebraMap K L (P.w 3 l')))

def w827992 : Prop := ∀ Q : System, Q.v602443 → Q.w834283 → Q.w738162

end w439130.w705092.Cone
