import Mathlib
import P.M31286
import P.M12491
import P.M62595
import P.M68187
import P.M58674

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821

open w099071 w211692 w160848 MvPolynomial Filter Topology
open w211692.Z (w608633 v088177 w754429)
open w598703 (w627172)

noncomputable section

section
variable (K : Type) {F F' ι I : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
def w287700 (δ : ℕ) (y : ι → F) (S : Finset ι) : Prop :=
  ∃ G : MvPolynomial ι K, G ≠ 0 ∧ G.totalDegree ≤ δ ∧ (∀ i ∈ G.vars, i ∈ S) ∧ aeval y G = 0
def v568754 (δ z : ℕ) (y : ι → F) : Prop := ∀ S : Finset ι, S.card = z + 1 → w287700 K δ y S
def w987886 (δ e : ℕ) (η : ι → F) (y : ι → F') : Prop :=
  (∀ G : MvPolynomial ι K, aeval η G = 0 → aeval y G = 0) ∧
  (∀ G : MvPolynomial ι K, G.totalDegree ≤ e → aeval y G = 0 → aeval η G = 0) ∧
  ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ w287700 K δ η S
variable {K}
def w369815 (t : I → F) (u : F) (m : Polynomial (MvPolynomial I K)) : F :=
  Polynomial.eval₂ (aeval t : MvPolynomial I K →ₐ[K] F).toRingHom u m
end

def w243048 : Prop :=
  ∀ (K F I ι : Type) [Field K] [Field F] [Algebra K F] [Fintype I] [Fintype ι] (M δ : ℕ) (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I K)) (G : MvPolynomial ι K), Fintype.card I ≤ M → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → (∀ j, (m j).natDegree ≤ δ ∧ (∀ k, ((m j).coeff k).totalDegree ≤ δ) ∧ aeval t (m j).leadingCoeff ≠ 0 ∧
      w369815 t (η j) (m j) = 0) → G.totalDegree ≤ δ → aeval η G ≠ 0 → ∃ R : Polynomial (MvPolynomial I K),
        R.coeff 0 ≠ 0 ∧ (R.coeff 0).totalDegree ≤ δ ^ (2 * M + 4) ∧ w369815 t (aeval η G) R = 0

def w976268 : Prop :=
  ∀ (K Ω F I ι : Type) [Field K] [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra K Ω] [Algebra K F] [Fintype ι]
    (t : I → Ω) (z : I → F) (y : ι → F) (m : ι → Polynomial (MvPolynomial I K)), AlgebraicIndependent K t →
    (∀ j, aeval z (m j).leadingCoeff ≠ 0 ∧ w369815 z (y j) (m j) = 0) → ∃ η : ι → Ω, (∀ j, w369815 t (η j) (m j) = 0) ∧
      ∀ G : MvPolynomial (I ⊕ ι) K, aeval (Sum.elim t η) G = 0 → aeval (Sum.elim z y) G = 0

def w775187 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ), Countable K → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → ∃ (w930011 : ℕ) (η : ι → ℂ), δ ≤ w930011 ∧ w930011 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ w987886 K w930011 (w930011 ^ 2) η y

def w078078 : Prop :=
  ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [Algebra K F] [Fintype ι] (δ : ℕ) (η l : ι → F),
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ w287700 K δ η S) → (∀ G : MvPolynomial ι K, G.totalDegree ≤ δ →
      aeval η G = 0 → ∑ j, aeval η (pderiv j G) * l j = 0) → ∃ D : Derivation K F F, ∀ j, D (η j) = l j

def w303248 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (F ι κ : Type) [Field F] [Algebra K F] [Fintype ι] [Fintype κ] (y l : ι → F) (w : κ → F),
    Countable K → (∀ G : MvPolynomial ι K, aeval y G = 0 → ∑ j, aeval y (pderiv j G) * l j = 0) →
    ∃ (E : IntermediateField K F) (φ : E →ₐ[K] ℂ) (D : Derivation K ℂ ℂ) (y' l' : ι → E) (w' : κ → E),
      (∀ j, y' j = y j ∧ l' j = l j ∧ D (φ (y' j)) = φ (l' j)) ∧ ∀ k, w' k = w k

def w466424 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ) (D : Derivation K ℂ ℂ), Countable K →
    2 * Fintype.card ι ≤ M → M ≤ δ → 2 ≤ δ → ∃ (w930011 : ℕ) (η : ι → ℂ) (D' : Derivation K ℂ ℂ), δ ≤ w930011 ∧
      w930011 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ w987886 K w930011 w930011 (Sum.elim η fun i => D' (η i)) (Sum.elim y fun i => D (y i))

def w069822 (D : ℂ → ℂ) (t P Q R : ℂ) : Prop :=
  Q ^ 3 ≠ R ^ 2 ∧ D P = D t * (P ^ 2 - Q) ∧ D Q = D t * (4 * (P * Q - R)) ∧ D R = D t * (6 * (P * R - Q ^ 2))

def w785269 : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (ι : Type) (f : ι → ℂ → ℂ) (A B : ι → MvPolynomial ι C),
    (∀ i, AnalyticAt ℂ (f i) 0 ∧ aeval (fun k => f k 0) (B i) ≠ 0 ∧ D (f i 0) = deriv (f i) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), deriv (f i) s * aeval (fun k => f k s) (B i) = aeval (fun k => f k s) (A i)) →
    ∀ H : MvPolynomial ι C, aeval (fun k => f k 0) H = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (fun k => f k s) H = 0

def w275580 : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C),
    (∀ i, D (t i) ≠ 0 ∧ w069822 D (t i) (P i) (Q i) (R i)) → H ≠ 0 → G ≠ 0 → aeval t H = 0 → aeval (w178212 Q R) G = 0 →
      ∃ N ≤ G.totalDegree, w528275 N (w178212 Q R 0) (w178212 Q R 1)

structure v010796 {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)) : Prop where
  w361913 : Countable k
  w477336 : algebraicClosure ℚ ℂ ≤ k
  mem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i)
  sub : I ⊆ T1
  ne : I.Nonempty
  ind : AlgebraicIndependent k fun i : I => x i
  alg : ∀ i, IsAlgebraic (IntermediateField.adjoin k (x '' (I : Set (Fin n)))) (x i)
  w562150 : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, w528275 N (x i) (x a)

def w938007 : Prop :=
  ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), v010796 k x J T1 I →
    ∃ (D : Derivation k ℂ ℂ) (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n))
      (g : Fin n → Fin 4 → ℂ), (∀ G : MvPolynomial (Fin n) k, aeval (w178212 Q R) G = 0 ↔ aeval x G = 0) ∧
      ∀ i, w069822 D (t i) (P i) (Q i) (R i) ∧ (D (t i) = 0 ↔ i ∈ J) ∧ (∀ e, D (g i e) = 0) ∧ (i ∉ J →
        (∀ b, a i = some b → b ∈ T1 \ I) ∧ g i 2 * w (a i) + g i 3 ≠ 0 ∧
          t i * (g i 2 * w (a i) + g i 3) = g i 0 * w (a i) + g i 1)

def w364640 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : MvPolynomial (Fin 2) ℚ, Φ.totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] Φ = 0 ↔ w528275 N x y

def w166946 : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k → v010796 k x J T1 I → 2 ≤ δ →
    ∃ ξ : Fin n → ℂ, w987886 K (δ ^ ex n) δ ξ x ∧ (∀ i a N, i ∉ J → w528275 N (ξ i) (ξ a) → N ≤ δ ^ ex n) ∧
      ∀ S : Finset (Fin n), Disjoint S J → (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ w528275 N (ξ i) (ξ a)) →
        S.card + w627172 K (fun i : J => ξ i) + I.card ≤ T1.card + w627172 K ξ

def v715206 (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (w099071.C.w297251 t) ℂ), AlgebraicIndependent ℚ t ∧
    FiniteDimensional (w099071.C.w297251 t) K₀ ∧ Module.finrank (w099071.C.w297251 t) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def v757291 {n : ℕ} (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (w145145 : Finset (Fin n)) (p : Fin n → ℂ) : Prop :=
  ∃ H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ), ∃ᶠ z in 𝓝[≠] p, w211692.w289926 z ∈ w211692.w122918 w413139 ∧
    ∃ (g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ), ∀ i, (g i).det ≠ 0 ∧
      g i 0 0 * z (a i) + g i 0 1 = z i * (g i 1 0 * z (a i) + g i 1 1) ∧ (i ∈ w145145 → g i 1 0 ≠ 0) ∧
      ∀ r s, (H i r s).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H i r s).evalEval t (g i r s) = 0

def w466814 (ν : ℕ → ℕ) (h n₀ : ℕ) : Prop :=
  ∀ n ≤ n₀, ∀ (δ : ℕ) (w413139 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (w145145 : Finset (Fin n)) (T : ℝ)
    (w421579 : Finset (Fin n → ℂ)), (∀ G ∈ w413139, G.totalDegree ≤ δ) → 1 ≤ T →
    (∀ z ∈ w421579, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ w046545 w413139 a w145145 g z) →
    (ν δ : ℝ) * T ^ ((1 : ℝ) / h) < (w421579.card : ℝ) → ∃ p ∈ w421579, v757291 w413139 a w145145 p

def w491099 (z : ℂ) : Fin 4 → ℂ := ![2 * Real.pi * Complex.I * z / 12, EisensteinSeries.E2 (UpperHalfPlane.ofComplex z),
  ModularForm.E₄ (UpperHalfPlane.ofComplex z), ModularForm.E₆ (UpperHalfPlane.ofComplex z)]
def w830936 {F : Type} [CommRing F] (y : Fin 4 → F) : Fin 4 → F :=
  ![1, y 1 ^ 2 - y 2, 4 * (y 1 * y 2 - y 3), 6 * (y 1 * y 3 - y 2 ^ 2)]

def w383877 : Prop :=
  ∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n × Fin 4) ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) → ∀ᶠ z in 𝓝[≠] p,
    (∀ j, eval (fun k => w491099 (z k.1) k.2) (F j) = 0) → (Matrix.of fun j i => ∑ e,
      eval (fun k => w491099 (z k.1) k.2) (pderiv (i, e) (F j)) * w830936 (w491099 (z i)) e).det = 0

def w233083 {ι : Type} [Fintype ι] (g : w920401.w523590 ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → Polynomial (Polynomial ℝ), ∀ᶠ x in 𝓝 p, g x = 0 → (∃ t, ∀ l ∈ Λ,
    (H l).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H l).evalEval t (x l) = 0) → ∀ i, i ∉ Λ → x i = p i

def w704127 {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} (K : w920401.w263970 c) (S : ℕ) (L : List (w920401.w523590 ι)) (g : w920401.w523590 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)) : Prop :=
  K.ok S L ∧ g ∈ w920401.W L ^ S ∧ 1 ≤ T ∧
    (∀ p, ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ S ∧ ∀ x, eval x F = g (Λ.piecewise x p)) ∧
    ∀ p ∈ P, g p = 0 ∧ (∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) ∧ ∀ p' ∈ P,
      (g (Λ.piecewise p' p) = 0 → w233083 g Λ (Λ.piecewise p' p)) ∧ ((∀ i, i ∉ Λ → p i = p' i) → p = p')

def w338309 : Prop :=
  ∀ (c : ℕ) (K : w920401.w263970 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (w920401.w523590 ι)) (g : w920401.w523590 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), w704127 K S L g Λ T P → ∀ p' ∈ P, (∀ p ∈ P, g (Λ.piecewise p' p) = 0) →
      P.card ≤ w920401.w731930 (c + 1) S

def w687506 : Prop :=
  ∀ (c : ℕ) (K : w920401.w263970 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (w920401.w523590 ι)) (g : w920401.w523590 ι)
    (Λ J : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), w704127 K S L g Λ T P → S ≤ e → e ≤ 2 ^ (2 * S) → J ⊆ Λ →
    (∀ j ∈ Λ, j ∉ J → w920401.w511861 ((2 * e) ^ S) (insert j J) P) → P.Nonempty →
      ∃ P', w920401.v932501 (w920401.w731930 (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / e)) P P' ∧
        (w920401.w511861 ((2 * e) ^ S) J P' ∨ ∃ p' ∈ P', ∀ p ∈ P', g (Λ.piecewise p' p) = 0)

def w549130 : Prop :=
  ∀ (c : ℕ) (K : w920401.w263970 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (w920401.w523590 ι)) (g : w920401.w523590 ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), w704127 K S L g Λ T P →
      (P.card : ℝ) ≤ w920401.w731930 (Λ.card + c + 11) S * T ^ (1 / (S : ℝ))

def v885041 (n h δ : ℕ) : ℕ := w731930 (4 * n + 19) (8 * δ + h + 6 * n + 16)
def w101355 : Prop := ∀ n h : ℕ, 1 ≤ h → w466814 (v885041 n h) h n

def w114032 : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ ℂ) (w413139 : Finset (MvPolynomial (Fin n) K)) (T w145145 : Finset (Fin n)) (a : Fin n → Fin n)
    (p : Fin n → ℂ), Countable K → (∀ i, 0 < (p i).im) → (∀ i ∈ w145145, a i = i) → (∀ i, i ∉ w145145 → a i ∈ T) →
    v757291 (w754429 w413139) a w145145 p → ∃ (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k ∧
      v010796 k x J T1 I ∧ T1.card + ((J \ w145145).image a).card ≤ I.card + T.card ∧ (∀ G ∈ w413139, aeval x G = 0) ∧
      ∀ G : MvPolynomial (Fin n) K, aeval x G = 0 → aeval (w211692.w289926 p) G = 0

structure v724991 (A B : ℕ) (ν : ℕ → ℕ) (n : ℕ) : Prop where
  one : 1 ≤ A
  abc : w733392.w386165 A B
  mono : Monotone ν
  le : ∀ x, x ≤ ν x
  w857491 : w466814 ν (4 * w927159 B) n

def w698149 (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (2 * w927159 B)
def w594461 {n : ℕ} (X : ℕ) (x : Fin n → ℂ) : Prop := ∃ i k, ∃ N ≤ X, w099071.v667774 N x i k

def v952115 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (w413139 : Finset (MvPolynomial (Fin n) K)),
    v724991 A B ν n → v715206 D K → 2 ≤ δ → (∀ i, IsAlgebraic K (x i)) → w608633 x r → r < n →
    (∀ G ∈ w413139, G.totalDegree ≤ δ ∧ aeval x G = 0) → w594461 ((4 * A * D * ν δ) ^ (2 * w927159 B)) x ∨
      ∃ (σ : ℂ →ₐ[K] ℂ) (T w145145 : Finset (Fin n)) (a : Fin n → Fin n) (p : Fin n → ℂ), T.card ≤ r ∧ v088177 T w145145 a x ∧
        (∀ i, 0 < (p i).im) ∧ v757291 (w754429 w413139) a w145145 p ∧ w211692.w289926 p = fun i => σ (x i)

def Core (al : Prop) : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r v : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ), v724991 A B ν n → v715206 D K → 2 ≤ δ →
    (al → ∀ i, IsAlgebraic K (x i)) → v568754 K δ v x → w608633 x r → r + v < n + w627172 K x → w594461 (w698149 ν A B D n δ) x

def w254642 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), v724991 A B ν n →
    v715206 D K → 2 ≤ δ → p.IsPrime → q.IsPrime → p ≤ q → w239815 K δ p → w316019 q < w316019 p →
      ∃ i k, ∃ N ≤ w698149 ν A B D n δ, (∀ y ∈ w687955 q, w528275 N (y i) (y k)) ∧ ¬ ∀ y ∈ w687955 p, w528275 N (y i) (y k)

def w662836 {k ι : Type} [Field k] (K : Set k) (δ : ℕ) (S : Finset ι) (G : MvPolynomial ι k) : Prop :=
  G ≠ 0 ∧ G.totalDegree ≤ δ ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def w586338 : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] [DecidableEq ι] (n δ : ℕ) (K : Subfield k) (I : Finset ι) (G : ι → MvPolynomial ι k),
    Fintype.card ι ≤ n → n ≤ δ → 2 ≤ δ → (∀ j, j ∉ I → w662836 K δ (insert j I) (G j)) →
    ∃ (R : ι → MvPolynomial ι k) (Qs : Finset (Ideal (MvPolynomial ι k))), Qs.card ≤ δ ^ n ∧
      (∀ j, w662836 K δ I (R j) ∧ (j ∉ I → ∀ x, eval x (R j) ≠ 0 → {u | eval (Function.update x j u) (G j) = 0}.Finite)) ∧
      (∀ q' ∈ Qs, q'.IsPrime ∧ (∀ j, j ∉ I → G j ∈ q') ∧ (∀ F ∈ q', F.vars ⊆ I → F = 0) ∧ ∀ e F, δ ≤ e →
        w662836 K e Finset.univ F → F ∉ q' → ∃ R' ∈ q' ⊔ Ideal.span {F}, w662836 K (e ^ (2 * n + 4)) I R') ∧
      ∀ q : Ideal (MvPolynomial ι k), q.IsPrime → (∀ j, j ∉ I → G j ∈ q) → (∃ j, R j ∈ q) ∨ ∃ q' ∈ Qs, q' ≤ q

def w660110 : Prop :=
  ∀ (n δ : ℕ) (K : IntermediateField ℚ ℂ) (f : ℕ → ℕ) (𝒬 : Set (Ideal (MvPolynomial (Fin n) ℂ))), n ≤ δ → 2 ≤ δ →
    Monotone f → (∀ x, x ≤ f x) → (∀ q ∈ 𝒬, q.IsPrime) →
    (∀ e q', δ ≤ e → q'.IsPrime → w239815 K e q' → ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f e ∧
      (∀ F ∈ Fs, w662836 (K : Set ℂ) (f e) Finset.univ F ∧ F ∉ q') ∧ ∀ q ∈ 𝒬, q' < q → ∃ F ∈ Fs, F ∈ q) →
    𝒬.Finite ∧ 𝒬.ncard ≤ ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 ∧
      ∀ q ∈ 𝒬, w239815 K ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) q

def w210499 : Prop :=
  ∀ (A B n e D : ℕ) (K : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ A → w733392.w386165 A B → v715206 D K →
    1 ≤ e → q.IsPrime → w239815 K e q → (∀ i c, w974330 c → (∀ x ∈ w687955 q, x i = c) → w843272 ((2 * A * D * e) ^ w927159 B : ℕ) c) ∧
      ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ w687955 q, ¬ w974330 (x i)) → (∀ x ∈ w687955 q, w528275 N (x i) (x k)) →
        N ≤ (2 * A * D * e) ^ w927159 B

def w319538 (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (w927159 B * 2 ^ (n + 10))

def w577461 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)), v724991 A B ν n →
    v715206 D K → n ≤ δ → 2 ≤ δ → w350593 K δ p → w133511 K ((w319538 ν A B D n)^[n + 2] δ) p

structure w772755 : Prop where
  rel : w243048
  lift : w976268
  w493601 : w243048 → w976268 → w775187
  w324956 : w078078
  emb : w078078 → w303248
  w676047 : w078078 → w775187 → w466424
  w786356 : w785269
  rat : w785269 → w275580
  log : w303248 → w364640 → w938007
  phi : w364640
  wz : w466424 → w275580 → w938007 → w364640 → w166946
  w281695 : w166946 → w364640 → w296383
  fork : w243048 → w976268 → w586338
  w220534 : w920401.w655437 → w920401.w672629 → w338309
  low : w920401.w655437 → w920401.w001650 → w586338 → w687506
  w361913 : w920401.w655437 → w338309 → w687506 → w549130
  w857491 : w920401.w655437 → w160848.K.w314734 → w549130 → w101355
  fin : w383877
  acc : w303248 → w275580 → w364640 → w383877 → w114032
  w475049 : w092627 → w558279 → v952115
  w824431 : v952115 → w114032 → w166946 → w364640 → Core True
  w456038 : Core True → Core False
  w802905 : Core False → w254642
  tree : w586338 → w660110
  w885355 : w558279 → w210499
  top : w660110 → w254642 → w364640 → w210499 → w577461
  num : w101355 → w577461 → w385621

theorem w846923 (l : w772755) : w296383 ∧ (w920401.w655437 → w920401.w672629 → w920401.w001650 → w160848.K.w314734 → w092627 → w558279 → w101355 ∧ w385621) :=
  have e := l.emb l.w324956
  have r := l.rat l.w786356
  have w := l.wz (l.w676047 l.w324956 (l.w493601 l.rel l.lift)) r (l.log e l.phi) l.phi
  have f := l.fork l.rel l.lift
  ⟨l.w281695 w l.phi, fun al w510753 hy w707046 h7 lo =>
    have p := l.w857491 al w707046 (l.w361913 al (l.w220534 al w510753) (l.low al hy f))
    ⟨p, l.num p (l.top (l.tree f) (l.w802905 (l.w456038 (l.w824431 (l.w475049 h7 lo) (l.acc e r l.phi l.fin) w l.phi))) l.phi (l.w885355 lo))⟩⟩

end

end w510821
