import P.M88061
import P.M53115

noncomputable section

namespace w439130.w705092.Cone
open MvPolynomial Module w439130.V w439130.V.w618655 w374723

structure v977017 {n : ℕ} (X : w523590 n) : Type 1 where
  Ω : Type
  [field : Field Ω]
  [charZero : CharZero Ω]
  [algebra : Algebra X.K Ω]
  u : Ω
  D : Fin (n + 1) → Derivation ℚ Ω Ω
  free : Transcendental X.K u
  top : IntermediateField.adjoin X.K {u} = ⊤
  euler : D 0 u = u ∧ ∀ a, D 0 (algebraMap X.K Ω a) = 0
  extend : ∀ j : Fin n, D j.succ u = 0 ∧ ∀ a, D j.succ (algebraMap X.K Ω a) = algebraMap X.K Ω (X.D j a)

attribute [instance] v977017.field v977017.charZero v977017.algebra

def w549286 (K : Type) {Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω) (w : Ω) : Prop :=
  O.valuation w = 1 ∧ ∀ (P : Polynomial K) (i : ℕ),
    O.valuation (algebraMap K Ω (P.coeff i)) ≤ O.valuation (Polynomial.aeval w P)

def System.v107955 (Q : System) {n : ℕ} (X : w523590 n) (c : ℕ) (x : Fin Q.N → X.K) : Prop := Q.w884527 x ∧ Q.v149832 x ∧
  (Q.w382262 x).encard ≤ c ∧ (∃ p₀, 0 < Q.wt p₀ ∧ x p₀ = 1) ∧ ∀ l, ∃ p, Q.pow x p = X.τ l

def System.v439092 (Q : System) {n : ℕ} {X : w523590 n} (R : v977017 X) (x : Fin Q.N → X.K) : Fin Q.N → R.Ω :=
  Q.v563462 R.u (algebraMap X.K R.Ω ∘ x)

def w868417 : Prop := ∀ (n : ℕ) (X : w523590 n), Nonempty (v977017 X)

def w599392 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (w : Ω) (O : ValuationSubring K),
  Transcendental K w → ∃ O' : ValuationSubring Ω, O'.comap (algebraMap K Ω) = O ∧ w549286 K O' w

def w970938 : Prop := ∀ (n : ℕ) (X : w523590 n) (O : ValuationSubring X.K), w556954 n O →
  ∃ π ≠ (0 : X.K), O.valuation π < 1 ∧ ∀ x, O.valuation x < 1 → x / π ∈ O

def w713456 : Prop := ∀ (n : ℕ) (X : w523590 n) (O : ValuationSubring X.K), w556954 n O →
  (∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), w927390 E u = 1 ∧ ∀ j x, E j x / x ∈ O) ∧
  ∃ (E : Fin n → Derivation ℚ X.K X.K) (u : Fin n → X.K), w927390 E u = 1 ∧ (∀ i, O.valuation (u i) = 1) ∧
    ∀ j, ∀ x ∈ O, E j x ∈ O

def w289413 : Prop := ∀ (n : ℕ) (X Y : w523590 n) (ι : Y.K →+* X.K) (R : v977017 X) (a : X.K) (O : ValuationSubring R.Ω),
  ι ∘ Y.τ = X.τ → a ≠ 0 → w549286 X.K O (R.u * algebraMap X.K R.Ω a) →
  w556954 n (O.comap ((algebraMap X.K R.Ω).comp ι)) → ∃ u u' : Fin n → Y.K,
    (∀ i, O.valuation (algebraMap X.K R.Ω (ι (u' i))) = 1) ∧ ∀ ξ : Fin (n + 1) → R.Ω,
      (∀ i, ξ i ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (Set.range (algebraMap X.K R.Ω ∘ ι)))) →
      O.valuation (w927390 R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (w927390 Y.D u))) ∧
        ((∀ i, O.valuation (ξ i) = 1) →
          O.valuation (w927390 R.D ξ) ≤ O.valuation (algebraMap X.K R.Ω (ι (w927390 Y.D u'))))

def w514632 : Prop := ∀ (n : ℕ) (X : w523590 n) (R : v977017 X) (O : ValuationSubring R.Ω) (ξ : Fin (n + 1) → R.Ω),
  (∀ a, algebraMap X.K R.Ω a ∈ O) → (O.valuation R.u = 1 → ∀ i, O.valuation (ξ i) = 1) → w927390 R.D ξ ∈ O

def v674092 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (u : Ω), Transcendental K u →
  (∀ (K₀ : Subfield K) (P : Polynomial K), Polynomial.aeval u P ∈ Subfield.closure (insert u (algebraMap K Ω '' K₀)) →
    ∀ i, P.coeff i ∈ K₀) ∧
  (IntermediateField.adjoin K {u} = ⊤ → ∀ (f : Ω) (e : ℕ), (∀ O : ValuationSubring Ω, (∀ a, algebraMap K Ω a ∈ O) →
    (u ∈ O → f ∈ O) ∧ (u ∉ O → f / u ^ e ∈ O)) → ∃ P : Polynomial K, P.natDegree ≤ e ∧ Polynomial.aeval u P = f)

def w110070 : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
  (μ : L), Q.v602443 → Q.w884527 x → μ ≠ 0 → Q.w884527 (Q.v563462 μ (ρ ∘ x)) ∧
    (∀ p, Q.pow (Q.v563462 μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p)) ∧ (Q.v149832 x → Q.v149832 (Q.v563462 μ (ρ ∘ x)) ∧
      Q.w382262 (Q.v563462 μ (ρ ∘ x)) = (fun z => (z.1, Q.v563462 μ (ρ ∘ z.2))) '' Q.w382262 x ∧
      ∀ (O : ValuationSubring L) (a : K), Q.w098372 x (O.comap ρ) a → Q.w098372 (Q.v563462 μ (ρ ∘ x)) O (μ * ρ a))

def w739255 : Prop := ∀ (Q : System) (n c j k : ℕ) (X : w523590 n) (R : v977017 X) (x : Fin Q.N → X.K), Q.v602443 → Q.w738162 →
  Q.v107955 X c x → ∃ f ∈ gen (Q.v439092 R x), f ≠ 0 ∧ ∀ O : ValuationSubring R.Ω, (∀ a : ℚ, (a : R.Ω) ∈ O) →
    ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.v439092 R x)) ∧ (Q.w767388 (Q.v439092 R x) O → ∀ i, O.valuation (ξ i) = 1) ∧
      ∀ a, Q.w098372 (Q.v439092 R x) O a → ∀ B, 1 ≤ B → (∀ p, O.valuation (Q.pow (Q.v439092 R x) p) ≤ B) → ∀ p,
        O.valuation (a ^ (j * Q.v538031 c) * (Q.pow (Q.v439092 R x) p ^ k * f)) ≤
          B ^ (n + 3) * O.valuation (w927390 R.D ξ) ^ (j * Q.v538031 c + k * Q.E + 1)

def System.w028488 (Q : System) {n : ℕ} {X Y : w523590 n} (ι : Y.K →+* X.K) (x : Fin Q.N → X.K) (a : X.K)
    (z : Fin Q.r × (Fin Q.N → X.K)) (l : Fin Q.q) (x' z' : Fin Q.N → Y.K) : Prop := ι ∘ Y.τ = X.τ ∧ a ≠ 0 ∧
  z ∈ Q.w382262 x ∧ ι ∘ x' = Q.v563462 a⁻¹ x ∧ ι ∘ z' = Q.v563462 a⁻¹ z.2 ∧ aeval z' (Q.δ z.1 l) ≠ 0

def w382368 : Prop := ∀ (Q : System) (n c j : ℕ) (X : w523590 n) (x : Fin Q.N → X.K), Q.v602443 → Q.w738162 → Q.v107955 X c x →
  ∃ (i : ℕ) (F : X.K), i ≤ (n + 3) * Q.W ∧ F ≠ 0 ∧ (∀ a ≠ (0 : X.K), F ∈ gen (Q.v563462 a⁻¹ x)) ∧ ∀ p p',
    (∀ O, ∀ a ≠ (0 : X.K), w556954 n O → Q.w098372 x O a → ∃ u, X.Le O ((j * Q.v538031 c + (n + 5) * Q.E + 1) * Q.W)
      (Q.pow x p * Q.pow x p' * a ^ ((j * Q.v538031 c + i) * Q.W) * F) u) ∧
    ∀ (Y : w523590 n) (ι : Y.K →+* X.K) a z l x' z' b, Q.w028488 ι x a z l x' z' →
      ι b = Q.pow x p * Q.pow x p' * a ^ ((j * Q.v538031 c + i) * Q.W) * F →
        Y.w455119 (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') ((j * Q.v538031 c + (n + 5) * Q.E + 1) * Q.W) b

def w337978 : Prop := w850248.w248227 → w850248.w469660 → w868417
def w164103 : Prop := w780792 → w850248.w248227 → w970938 → w713456
def w662846 : Prop := w524718 → w713456 → w289413
def w154407 : Prop := w850248.w248227 → w850248.w469660 → w110070 → w739255
def w383278 : Prop := w524718 → w868417 → w599392 → w289413 → w514632 → v674092 → w110070 → w739255 →
  w382368

end w439130.w705092.Cone
