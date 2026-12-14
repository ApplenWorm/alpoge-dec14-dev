import P.M84763
import P.M50856
import P.M53518

noncomputable section

open Metric Set Topology Module w439130.V.w052580

namespace w439130.w705092.v746865
open w772194 (v506607 w142498 w984732 w685947 v748001 w744866 w492717 w021680 w379750)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

variable (k) in
structure w806482 (y : Fin d → K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) : Prop where
  mem : ∀ i, z i ∈ S ∧ z i ≠ 0
  span : ∀ w ∈ S, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
    KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)
  coprime : ∀ i, ∀ w ∈ S, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ S → w / z i ∈ S
  monomial : ∃ l, y l ≠ 0 ∧ (∀ j, y j / y l ∈ S) ∧ w938749 (fun j => y j / y l) / ∏ i, z i ^ a i ∈ S ∧
    (∏ i, z i ^ a i) / w938749 (fun j => y j / y l) ∈ S

def w449565 (y : Fin d → K) (A : Subalgebra k K) (z : Fin n → K) (a : Fin n → ℕ) : Prop :=
  Algebra.FormallySmooth k A ∧ w806482 k y A z a

def v108557 (A : Subalgebra k K) (s : K) : Subalgebra k K := Algebra.adjoin k (insert s⁻¹ A)

variable (k) in
def w546738 {M : ℕ} (w : Fin M → K) (s : K) : Subalgebra k K := Algebra.adjoin k (range fun i => w i / s)

def v511422 (D : Fin n → Derivation k K K) (z : Fin n → K) : K := (Matrix.of fun i j => D j (z i)).det

variable (k) in
structure v420879 (y : Fin d → K) (n : ℕ) where
  M : ℕ
  N : ℕ
  w : Fin M → K
  o : Fin (n + 1) → Fin M
  s : Fin N → Fin M
  z : Fin N → Fin n → K
  a : Fin N → Fin n → ℕ
  D : Basis (Fin n) K (Derivation k K K)
  one : w (o 0) = 1
  basis : IsTranscendenceBasis k fun i : Fin n => w (o i.succ)
  dual : ∀ i j, D j (w (o i.succ)) = if i = j then 1 else 0
  ne : ∀ b, w (s b) ≠ 0
  top : IntermediateField.adjoin k (range w) = ⊤
  dom : ∀ i, w685947 k (w ∘ o) (w i) ∧ w685947 k (w ∘ s) (w i)
  w667821 : ∀ b, w449565 y (w546738 k w (w (s b))) (z b) (a b)

namespace v420879
variable {y : Fin d → K} (A : v420879 k y n)

def v932159 (i : Fin n) : K := A.w (A.o i.succ)
def σ (b : Fin A.N) : K := A.w (A.s b)
def ring (b : Fin A.N) : Subalgebra k K := w546738 k A.w (A.σ b)
def w907786 (b : Fin A.N) : K := v511422 A.D (A.z b)
def w569275 (b : Fin A.N) : K := A.w907786 b / v516291 (A.a b) (A.z b)

def w650763 (c : ℕ) : Prop := (∀ O : ValuationSubring K, (∀ x : k, algebraMap k K x ∈ O) → ∃ b, ∀ x ∈ A.ring b, x ∈ O) ∧
  ∀ b, A.w907786 b ≠ 0 ∧ IsTranscendenceBasis k (A.z b) ∧ IsFractionRing (A.ring b) K ∧ ∀ b',
    (∀ i, (A.σ b / A.σ b') ^ c * A.z b i ∈ A.ring b') ∧ (A.σ b / A.σ b') ^ c * (A.w907786 b' / A.w907786 b) ∈ A.ring b' ∧
      (A.σ b / A.σ b') ^ c * (A.w569275 b / A.w569275 b') ∈ A.ring b'

def w077896 (R : Subalgebra k K) : Prop := (∀ i, A.w i ∈ R) ∧ (∀ i, y i ∈ R ∧ ∀ j, (y i - y j)⁻¹ ∈ R) ∧
  ∀ b, (A.σ b)⁻¹ ∈ R ∧ A.w907786 b ∈ R ∧ (A.w907786 b)⁻¹ ∈ R ∧ ∀ i, (A.z b i)⁻¹ ∈ R

end v420879

def w857359 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ),
  (∀ ξ : Fin n → K, IsTranscendenceBasis k ξ →
    ∃ D : Basis (Fin n) K (Derivation k K K), ∀ i j, D j (ξ i) = if i = j then 1 else 0) ∧
  ∀ D : Basis (Fin n) K (Derivation k K K),
    (∀ (d : ℕ) (y : Fin d → K), Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
      ∃ b : Fin n → Fin d, IsTranscendenceBasis k (y ∘ b)) ∧
    (w502629 k K n → ∀ z : Fin n → K, IsTranscendenceBasis k z ↔ v511422 D z ≠ 0) ∧
    ∀ D' : Basis (Fin n) K (Derivation k K K), ∃ c ≠ (0 : K), ∀ u, w927390 D' u = c * w927390 D u

def w690596 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (v827334 k K) → w502629 k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ Y : v827334 k K, ∀ b,
    Algebra.FormallySmooth k (Y.w667821 b) ∧ ∀ q : PrimeSpectrum (Y.w667821 b), q.asIdeal.IsMaximal →
      ∃ (z : Fin n → K) (a : Fin n → ℕ), w806482 k y (w730142 (Y.w667821 b) q) z a

def w390787 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (A : Subalgebra k K), ∀ s ∈ A, s ≠ 0 →
  (∀ x, x ∈ v108557 A s ↔ ∃ e : ℕ, s ^ e * x ∈ A) ∧ (Algebra.FormallySmooth k A → Algebra.FormallySmooth k (v108557 A s)) ∧
    ∀ (n d : ℕ) (y : Fin d → K) (z : Fin n → K) (a : Fin n → ℕ), w806482 k y A z a → w806482 k y (v108557 A s) z a

def w690398 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K) (A : Subalgebra k K)
  (q : PrimeSpectrum A) (z : Fin n → K) (a : Fin n → ℕ), A.FG → w806482 k y (w730142 A q) z a →
    ∃ s : A, s ∉ q.asIdeal ∧ w806482 k y (v108557 A s) z a

def w339065 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : v827334 k K) (P : Subalgebra k K → Prop),
  (∀ b (q : PrimeSpectrum (Y.w667821 b)), q.asIdeal.IsMaximal → ∃ s : Y.w667821 b, s ∉ q.asIdeal ∧ P (v108557 (Y.w667821 b) s)) →
  ∃ (M N : ℕ) (w : Fin (M + 1) → K) (s : Fin N → Fin (M + 1)), w 0 = 1 ∧ IntermediateField.adjoin k (range w) = ⊤ ∧
    (∀ i, w685947 k (w ∘ s) (w i)) ∧ ∀ b, w (s b) ≠ 0 ∧ P (w546738 k w (w (s b)))

def w572412 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K),
  Nonempty (v827334 k K) → w502629 k K n → Function.Injective y → y 0 = 0 → y 1 = 1 → Nonempty (v420879 k y n)

def w265376 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (D : Basis (Fin n) K (Derivation k K K)) (z z' : Fin n → K)
  (a a' : Fin n → ℕ), Function.Injective y → w806482 k y A z a → w806482 k y A z' a' →
    v511422 D z ≠ 0 ∧ v511422 D z' / v511422 D z ∈ A ∧ v511422 D z' / v516291 a' z' / (v511422 D z / v516291 a z) ∈ A

def w198344 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : v420879 k y n), Function.Injective y → ∃ c, A.w650763 c

def v897773 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n M : ℕ) (A : Subalgebra k K)
  [IsFractionRing A K] (z : Fin n → K) (x : Fin M → K), Algebra.adjoin k (range (Sum.elim z x)) = A →
  Algebra.FormallySmooth k A → IsTranscendenceBasis k z → (∀ j, ∃ c : Fin n → K, (∀ i, c i ∈ A) ∧
    KaehlerDifferential.D k K (x j) = ∑ i, c i • KaehlerDifferential.D k K (z i)) →
  ∃ (f : Fin M → MvPolynomial (Fin n ⊕ Fin M) k) (g : MvPolynomial (Fin n ⊕ Fin M) k),
    (∀ i, MvPolynomial.aeval (Sum.elim z x) (f i) = 0 ∧ ∀ j,
      MvPolynomial.aeval (Sum.elim z x) (MvPolynomial.pderiv (Sum.inr j) (f i)) = if i = j then 1 else 0) ∧
    MvPolynomial.aeval (Sum.elim z x) g = 1 ∧
      ∀ h, MvPolynomial.aeval (Sum.elim z x) h = 0 → g * h ∈ Ideal.span (range f)

def w524132 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (d r : ℕ) (y : Fin (d + 2) → K) (x : Fin r → K),
  y 1 = 1 → Algebra.IsAlgebraic (IntermediateField.adjoin k (range y)) K →
    ∃ (s : K) (e : ℕ), s ≠ 0 ∧ ∀ i, w685947 k (fun a => y a ^ e) (s * x i)

def w999350 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n d : ℕ) (y : Fin (d + 2) → K) (S : Set K)
  (z : Fin n → K) (a : Fin n → ℕ) (D : Fin n → Derivation k K K) (O : ValuationSubring K), y 0 = 0 → w806482 k y S z a →
  (∀ x ∈ S, x ∈ O) → ∃ u : Fin n → K, ((∀ i j, i ≠ j → O.valuation (y i - y j) = 1) → ∀ i, O.valuation (u i) = 1) ∧
    O.valuation (w927390 D u) = O.valuation (v511422 D z / v516291 a z)

variable [Algebra k ℂ]

def w703009 (R : Subalgebra k K) : Type := R →ₐ[k] ℂ

open Classical in
def w703009.val {R : Subalgebra k K} (s : K) (φ : w703009 R) : ℂ := if h : s ∈ R then (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ else 0

instance (R : Subalgebra k K) : TopologicalSpace (w703009 R) := .induced (fun φ s => φ.val s) Pi.topologicalSpace

def w703009.v821038 {R : Subalgebra k K} {ι : Type} (s : ι → K) (φ : w703009 R) (i : ι) : ℂ := φ.val (s i)

def w894713 (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) : Subalgebra k K :=
  Algebra.adjoin k (insert t (insert (MvPolynomial.aeval ξ Δ)⁻¹ (range ξ)))

def w571285 (ξ : Fin n → K) (t : K) (Δ : MvPolynomial (Fin n) k) (Ω : Set (w703009 (w894713 ξ t Δ))) :
    w166840 (w703009 (w894713 ξ t Δ)) n := ⟨Ω, w703009.v821038 ξ, MvPolynomial.map (algebraMap k ℂ) Δ⟩

section
variable {R : Subalgebra k K} (U : w166840 (w703009 R) n)

def v028177 (D : Fin n → Derivation k K K) : Prop := ∀ s ∈ R, ∀ j, D j s ∈ R ∧ ∀ O τ, U.w166675 O τ → ∀ ζ ∈ O,
  fderiv ℂ (w703009.val s ∘ τ) ζ (w984732 j) = (τ ζ).val (D j s)

variable (R) in
def v798222 : Prop := ∀ (ι : Type) [Fintype ι] (g : ι → K) (f : K), (∀ i, g i ∈ R) → f ∈ R → w685947 k g f →
  ∃ B : ℝ, ∀ φ : w703009 R, ‖φ.val f‖ ^ 2 ≤ B * w142498 (φ.v821038 g)

def w925072 : Prop := ∀ h, U.w418478 h → (∃ φ ∈ U.Ω, h φ ≠ 0) → ∃ f ≠ (0 : K), ∀ (ι : Type) [Fintype ι] [Nonempty ι]
  (g : ι → K) (s : K) (B : ℝ), (∀ i, g i ∈ R) → s ∈ R → (∀ φ ∈ U.Ω, ‖h φ * φ.val s‖ ^ 2 ≤ B * w142498 (φ.v821038 g)) →
    w685947 k g (f * s)

structure w126579 (ξ : Fin n → K) (D : Fin n → Derivation k K K) : Prop where
  fg : R.FG
  w023062 : U.w712291
  w823947 : IsClopen U.Ω
  proj : U.p = w703009.v821038 ξ
  w998366 : ∀ s ∈ R, U.w418478 (w703009.val s)
  w218442 : v028177 U D
  w483221 : v798222 R
  w833226 : w925072 U

def v420879.v668546 {y : Fin d → K} (A : v420879 k y n) (c : ℕ) (φ : w703009 R) : ℝ :=
  Real.log (w142498 (φ.v821038 fun b => A.σ b ^ c * A.w569275 b)) - c * U.α φ

def v420879.w374000 {y : Fin d → K} (A : v420879 k y n) (b : Fin A.N) (T : v930162 (w703009 R) n) : Prop :=
  (∀ φ ∈ T.V.Ω, T.V.p φ = φ.v821038 (A.z b) ∧ T.J φ = φ.val (A.w907786 b)) ∧ ∃ Φ : v506607 n → w703009 (A.ring b),
    ContinuousOn Φ (closedBall T.c (2 * T.r)) ∧ (∀ ζ ∈ closedBall T.c (2 * T.r), (Φ ζ).v821038 (A.z b) = ζ) ∧
      ∀ ζ ∈ T.v202846, ∀ s ∈ A.ring b, (T.ι ζ).val s = (Φ ζ).val s

end

def w507061 (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ},
    (Fin n → K) → K → MvPolynomial (Fin n) k → v748001 n → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (ξ : Fin n → K) (t : K)
    (Δ : MvPolynomial (Fin n) k) (Z : v748001 n), w744866 ξ t Δ Z → P ξ t Δ Z

def w009306 : Prop := w507061 fun {k _} _ _ _ _ {n} ξ t Δ Z =>
  IsEmbedding (fun φ : w703009 (w894713 ξ t Δ) => (φ.v821038 ξ, φ.val t)) ∧
  range (fun φ : w703009 (w894713 ξ t Δ) => (φ.v821038 ξ, φ.val t)) = Z.w715738 ∧ MvPolynomial.aeval ξ Δ ≠ 0 ∧
  (∀ S : Polynomial (MvPolynomial (Fin n) k), w492717 ξ t S ∈ w894713 ξ t Δ ∧
    ∀ φ : w703009 (w894713 ξ t Δ), φ.val (w492717 ξ t S) = w021680 (w379750 S) (φ.v821038 ξ, φ.val t)) ∧
  ∀ s ∈ w894713 ξ t Δ, ∀ᶠ e : ℕ in Filter.atTop,
    ∃ S : Polynomial (MvPolynomial (Fin n) k), w492717 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s

def w823491 : Prop := w507061 fun ξ t Δ _ => (w571285 ξ t Δ univ).w169128 ∧
  Nonempty (w703009 (w894713 ξ t Δ)) ∧ ∀ s ∈ w894713 ξ t Δ, (w571285 ξ t Δ univ).w418478 (w703009.val s)

def w210526 : Prop := w507061 fun {k K} _ _ _ _ {n} ξ t Δ _ => ∀ D : Fin n → Derivation k K K,
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) → v028177 (w571285 ξ t Δ univ) D

def w546228 : Prop := w507061 fun ξ t Δ _ => v798222 (w894713 ξ t Δ)

def w572506 : Prop := w507061 fun ξ t Δ _ => ∀ Ω, IsClopen Ω → w925072 (w571285 ξ t Δ Ω)

def w555688 : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (ξ : Fin n → K) (D : Fin n → Derivation k K K) (u : ι → K), Nonempty (v827334 k K) → IsTranscendenceBasis k ξ →
  (∀ i j, D j (ξ i) = if i = j then 1 else 0) →
    ∃ (R : Subalgebra k K) (U : w166840 (w703009 R) n), w126579 U ξ D ∧ ∀ i, u i ∈ R

def w348891 : Prop := ∀ (k K ι : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (A : Subalgebra k K) (x : ι → K),
  Algebra.adjoin k (range x) = A → IsClosedEmbedding (w703009.v821038 x : w703009 A → ι → ℂ) ∧
    range (w703009.v821038 x : w703009 A → ι → ℂ) = {v | ∀ h : MvPolynomial ι k, MvPolynomial.aeval x h = 0 → MvPolynomial.aeval v h = 0}

def w299670 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ) (y : Fin d → K)
  (A : Subalgebra k K) [IsFractionRing A K] (z : Fin n → K) (a : Fin n → ℕ), A.FG → w449565 y A z a →
    IsTranscendenceBasis k z → IsLocalHomeomorph (w703009.v821038 z : w703009 A → v506607 n)

def w023189 : Prop := ∀ (n : ℕ) (E : Type) [TopologicalSpace E] (p : E → v506607 n) (Q : Set E),
  IsLocalHomeomorph p → IsCompact Q → ∃ (N : ℕ) (c : Fin N → v506607 n) (r : Fin N → ℝ) (Φ : Fin N → v506607 n → E),
    (∀ γ, 0 < r γ ∧ ContinuousOn (Φ γ) (closedBall (c γ) (2 * r γ)) ∧ ∀ ζ ∈ closedBall (c γ) (2 * r γ), p (Φ γ ζ) = ζ) ∧
      ∀ x ∈ Q, ∃ γ, p x ∈ ball (c γ) (r γ) ∧ Φ γ (p x) = x

def w839961 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (A R : Subalgebra k K)
  [IsFractionRing A K] [Nonempty (w703009 R)] (z : Fin n → K), A ≤ R → R.FG → (∀ i, z i ∈ A) → IsTranscendenceBasis k z →
  ∃ (H : MvPolynomial (Fin n) ℂ) (e : w703009 A → w703009 R), H ≠ 0 ∧ ContinuousOn e {φ | MvPolynomial.eval (φ.v821038 z) H ≠ 0} ∧
    ∀ φ : w703009 A, MvPolynomial.eval (φ.v821038 z) H ≠ 0 → ∀ ψ : w703009 R, ψ = e φ ↔ ∀ s ∈ A, ψ.val s = φ.val s

def v717034 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n : ℕ) (R : Subalgebra k K)
  (U : w166840 (w703009 R) n) (ξ z : Fin n → K) (D : Fin n → Derivation k K K), w126579 U ξ D → (∀ i, z i ∈ R) →
  v511422 D z ≠ 0 → (v511422 D z)⁻¹ ∈ R → U.Indep (fun i => w703009.val (z i)) 1 ∧ ∀ H : MvPolynomial (Fin n) ℂ, H ≠ 0 →
    ∃ V J, U.w575226 V J ∧ V.Ω = {φ ∈ U.Ω | MvPolynomial.eval (φ.v821038 z) V.Δ ≠ 0} ∧
      (∀ ζ, MvPolynomial.eval ζ V.Δ ≠ 0 → MvPolynomial.eval ζ H ≠ 0) ∧
        ∀ φ ∈ V.Ω, V.p φ = φ.v821038 z ∧ J φ = φ.val (v511422 D z)

def w693080 (P : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n d : ℕ} {y : Fin (d + 2) → K}
    {R : Subalgebra k K}, v420879 k y n → w166840 (w703009 R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d c : ℕ) (y : Fin (d + 2) → K) (A : v420879 k y n)
    (R : Subalgebra k K) (U : w166840 (w703009 R) n), Function.Injective y → y 0 = 0 → y 1 = 1 → A.w650763 c → A.w077896 R →
      w126579 U A.v932159 A.D → P A U c

def w512201 : Prop := w693080 fun A U _ => ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → v930162 _ _),
  v665085 U T ∧ ∀ γ, A.w374000 (b γ) (T γ)

def w920481 : Prop := w693080 fun {_ _} _ _ _ _ {_ _ y _} A U c => U.w919787 (w703009.v821038 y) ∧
  ∀ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → v930162 _ _), v665085 U T → (∀ γ, A.w374000 (b γ) (T γ)) →
    w731189 U (w703009.v821038 y) (A.v668546 U c) T (fun γ => w703009.val (A.σ (b γ))) (A.a ∘ b) c

def w343400 : Prop := w693080 fun {k K} _ _ _ _ {_ _ y _} A U c => ∀ q : ℕ, 0 < q →
  U.w618655 (A.v668546 U c - v034202 (w703009.v821038 y) + (q : ℝ)⁻¹ • U.α) → ∃ (e : ℕ) (f : K), 0 < e ∧ f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ j, ∃ i,
      O.valuation (y j ^ (e * q) * f) ≤ O.valuation (A.w569275 b) ^ (e * q) * O.valuation (A.w (A.o i)) ^ e

end w439130.w705092.v746865
