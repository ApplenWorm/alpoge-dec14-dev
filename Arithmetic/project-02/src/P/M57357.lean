import P.M93737

namespace w439130.w902588

open scoped Classical
open Polynomial

def v211053.w438562 {k F : Type} [Field k] [Field F] [Algebra k F] (D : v211053 k F) : ℤ :=
  D.sum fun _ n => max 0 (-n)

def w205338.v438354 {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    [Algebra F E] [IsScalarTower k F E] (σ : E ≃ₐ[F] E) : w205338 k E E where
  σ := σ.toRingEquiv
  τ := RingEquiv.refl k
  comm c := by
    simp only [AlgEquiv.coe_ringEquiv, RingEquiv.refl_apply]
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]

def w643451 (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
    [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F']
    [IsScalarTower k F F'] : Prop :=
  IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ ∧
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
      (IsScalarTower.toAlgHom k F F'))

def w458836 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (P : w877358 k F) (a b : F), a ≠ 0 → b ≠ 0 → P.v121985 (a * b) = P.v121985 a + P.v121985 b

def w290944 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (P : w877358 k F) (n : ℤ) (a b : F), P.v494659 n a → P.v494659 n b → P.v494659 n (a + b)

def w620385 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (P : w877358 k F) (c : k), c ≠ 0 → P.v121985 (algebraMap k F c) = 0

def w420554 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (P : w877358 k F) (a : F), a ∈ P.R ↔ P.v494659 0 a

def w478370 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (P : w877358 k F), ∃ z : F, P.v121985 z = 1

def w424825 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (P : w877358 k F) (a : F), P.v494659 0 a → P.v494659 1 (a - algebraMap k F (P.val a))

def w660009 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (a : F), a ≠ 0 → {P : w877358 k F | P.v121985 a ≠ 0}.Finite

def w465028 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (a : F), a ≠ 0 → (v964276 k a).v957260 = 0

def w666434 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (a : F), (∀ P : w877358 k F, P.v494659 0 a) → ∃ c : k, a = algebraMap k F c

def w419132 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F],
  Infinite (w877358 k F)

def w653838 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) →
    FiniteDimensional (IntermediateField.adjoin k {x}) F ∧
    (v964276 k x).w438562 = (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)

def w540610 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (x : F), (∀ c : k, x ≠ algebraMap k F c) → ∃ D : Derivation k F F, D x = 1

def w259040 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (D D' : Derivation k F F) (x : F), D x = 1 → D' = D' x • D

def w246001 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (E : v211053 k F), FiniteDimensional k (w169090 k E)

def w312677 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (E : v211053 k F) (f : F), f ∈ w169090 k E ↔ ∀ P : w877358 k F, P.v494659 (-(E P)) f

def w870793 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F) (E : v211053 k F),
    (Module.finrank k (w169090 k E) : ℤ) - Module.finrank k (w169090 k (Φ.K - E)) = E.v957260 + 1 - w236986 k F

def w407845 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F), Φ.K.v957260 = 2 * (w236986 k F : ℤ) - 2

def w489125 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  w030724 k (RatFunc k) ∧ w236986 k (RatFunc k) = 0

def w731014 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k],
  (∀ P : w877358 k (RatFunc k),
    (∃ a : k, P.v121985 (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∨ P.v121985 RatFunc.X = -1) ∧
  (∀ a : k, ∃! P : w877358 k (RatFunc k), P.v121985 (RatFunc.X - algebraMap k (RatFunc k) a) = 1) ∧
  (∃! P : w877358 k (RatFunc k), P.v121985 RatFunc.X = -1)

def w503973 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (P : w877358 k F) (z : F), P.v121985 z = 1 →
    ∃ φ : F →ₐ[k] LaurentSeries k, (∀ f, φ f = P.v891008 z f) ∧
      φ z = HahnSeries.single (1 : ℤ) (1 : k)

def w402676 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (P : w877358 k F) (z f : F), P.v121985 z = 1 → f ≠ 0 →
    (∀ i < P.v121985 f, P.v010477 z i f = 0) ∧ P.v010477 z (P.v121985 f) f ≠ 0

def w573024 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (P : w877358 k F) (z f g : F) (m N : ℤ) (c : ℤ → k), P.v121985 z = 1 → P.v494659 0 g → m ≤ N →
    f = (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g →
    (∀ i < m, P.v010477 z i f = 0) ∧ ∀ i ∈ Finset.Ico m N, P.v010477 z i f = c i

def w491458 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (P : w877358 k F) (z : F) (a : Derivation ℤ F F) (b : Derivation ℤ k k),
    P.v121985 z = 1 → (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    ((∀ f ∈ P.R, a f ∈ P.R) ↔ a z ∈ P.R) ∧
    ∀ (f : F) (i : ℤ), P.v010477 z i (a f) = b (P.v010477 z i f) +
      ∑ j ∈ Finset.Icc (P.v121985 (a z)) (i + 1 - P.v121985 f),
        P.v010477 z j (a z) * ((i - j + 1 : ℤ) : k) * P.v010477 z (i - j + 1) f

def w054896 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F) (P : w877358 k F) (z z' f : F), P.v121985 z = 1 → P.v121985 z' = 1 →
    P.v010477 z (-1) (f / Φ.D z) = P.v010477 z' (-1) (f / Φ.D z')

def w457985 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ Ψ : Frame k F) (P : w877358 k F) (f : F), Φ.v163401 P f = Ψ.v163401 P (f * Ψ.D Φ.x)

def w099935 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F) (f : F), ∃ S : Finset (w877358 k F),
    (∀ P ∉ S, Φ.v163401 P f = 0) ∧ ∑ P ∈ S, Φ.v163401 P f = 0

def w542194 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F) (P : w877358 k F) (g : F), g ≠ 0 → Φ.v163401 P (Φ.D g / g) = (P.v121985 g : k)

def v610620 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F) (E : v211053 k F) (S : Finset (w877358 k F)) (h : w877358 k F → F),
    (∃ f : F, (∀ P ∈ S, P.v494659 (-(E P)) (f - h P)) ∧ ∀ P ∉ S, P.v494659 (-(E P)) f) ↔
      ∀ q ∈ Φ.R 1 (-E), ∑ P ∈ S, Φ.v163401 P (h P * q) = 0

def w014210 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (S : Finset (w877358 k F)) (h : w877358 k F → F) (n : w877358 k F → ℤ),
    ∃ f : F, ∀ P ∈ S, P.v494659 (n P) (f - h P)

def w056772 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (S : Finset (w877358 k F)) (Q : w877358 k F) (h : w877358 k F → F) (n : w877358 k F → ℤ), Q ∉ S →
    ∃ f : F, (∀ P ∈ S, P.v494659 (n P) (f - h P)) ∧ ∀ P ∉ S, P ≠ Q → P.v494659 0 f

def w971805 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [w030724 k F] [w030724 k E]
  (P : w877358 k F), ∃ S : Finset (w877358 k E), (∀ Q, Q.v746011 F = P ↔ Q ∈ S) ∧
    ∑ Q ∈ S, Q.w444202 F = Module.finrank F E

def w898008 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [w030724 k F] [w030724 k E]
  (Q : w877358 k E) (f : F), f ≠ 0 → Q.v121985 (algebraMap F E f) = Q.w444202 F * (Q.v746011 F).v121985 f

def w970130 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [w030724 k F] [w030724 k E],
  ∃ S : Finset (w877358 k E), (∀ Q ∉ S, Q.w444202 F = 1) ∧
    2 * (w236986 k E : ℤ) - 2 = Module.finrank F E * (2 * (w236986 k F : ℤ) - 2) +
      ∑ Q ∈ S, ((Q.w444202 F : ℤ) - 1)

def w294393 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [w030724 k F] [w030724 k E]
  (P : w877358 k F) (f : E), f ≠ 0 → ∃ S : Finset (w877358 k E), (∀ Q, Q.v746011 F = P ↔ Q ∈ S) ∧
    P.v121985 (Algebra.norm F f) = ∑ Q ∈ S, Q.v121985 f

def w082313 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [w030724 k F]
  [w030724 k E] (P : w877358 k F) (f : E), (∀ Q : w877358 k E, Q.v746011 F = P → Q.v494659 0 f) →
    ∃ S : Finset (w877358 k E), (∀ Q, Q.v746011 F = P ↔ Q ∈ S) ∧
      (∀ i, P.v494659 0 ((LinearMap.mulLeft F f).charpoly.coeff i)) ∧
      ∑ i ∈ Finset.range ((LinearMap.mulLeft F f).charpoly.natDegree + 1),
          C (P.val ((LinearMap.mulLeft F f).charpoly.coeff i)) * X ^ i =
        ∏ Q ∈ S, (X - C (Q.val f)) ^ Q.w444202 F

def w012624 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [w030724 k F] [w030724 k E] (Q Q' : w877358 k E), Q.v746011 F = Q'.v746011 F →
    ∃ σ : E ≃ₐ[F] E, Q.v412612 (w205338.v438354 σ) = Q'

def v891957 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [IsGalois F E]
  [w030724 k F] [w030724 k E] (Q : w877358 k E) (z : E), Q.v121985 z = 1 →
    Nat.card {σ : E ≃ₐ[F] E // Q.v412612 (w205338.v438354 σ) = Q} = Q.w444202 F ∧
    ∀ σ τ : E ≃ₐ[F] E, Q.v412612 (w205338.v438354 σ) = Q →
      Q.v412612 (w205338.v438354 τ) = Q → Q.val (σ z / z) = Q.val (τ z / z) → σ = τ

def w619956 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (f g : F), (∀ c : k, f ≠ algebraMap k F c) →
    (g ∈ integralClosure (Algebra.adjoin k {f}) F ↔ ∀ P : w877358 k F, P.v494659 0 f → P.v494659 0 g)

def w544233 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (A B : v211053 k F) (s t u v : F), s ∈ w169090 k A → t ∈ w169090 k A → s ≠ 0 → t ≠ 0 →
    (∀ P : w877358 k F, P.v121985 s + A P = 0 ∨ P.v121985 t + A P = 0) →
    u ∈ w169090 k B → v ∈ w169090 k B → s * u + t * v = 0 →
    ∃ w ∈ w169090 k (B - A), u = t * w ∧ v = -(s * w)

def w530961 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F) (n : ℤ), (n = 2 ∧ 3 ≤ w236986 k F) ∨ (n = 3 ∧ 2 ≤ w236986 k F) →
    IntermediateField.adjoin k {f : F | ∃ q ∈ Φ.R n 0, ∃ q' ∈ Φ.R n 0, q' ≠ 0 ∧ f = q / q'} = ⊤

def w497578 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (k' : Type) [Field k'] [Algebra k k'] [IsAlgClosed k'],
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : Algebra k' F') (_ : Algebra F F')
    (_ : IsScalarTower k k' F') (_ : IsScalarTower k F F'), w030724 k' F' ∧ w643451 k F k' F'

def w921352 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F],
  IsDomain (TensorProduct k F F)

def w064521 (Stmt : ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F']
    [Algebra k F] [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F'], Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Field k'] [Field F'] [Algebra k F] [Algebra k k']
    [Algebra k F'] [Algebra k' F'] [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F'],
    w030724 k F → w030724 k' F' → w643451 k F k' F' → Stmt k F k' F'

def w663416 : Prop := w064521 fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  w236986 k' F' = w236986 k F

def w287096 : Prop := w064521 fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ P' : w877358 k' F', (∃ P : w877358 k F, P'.R.comap (algebraMap F F') = P.R ∧
      ∀ f : F, P'.v121985 (algebraMap F F' f) = P.v121985 f) ∨
    ∀ f : F, P'.v494659 0 (algebraMap F F' f)) ∧
  ∀ P : w877358 k F, ∃! P' : w877358 k' F', P'.R.comap (algebraMap F F') = P.R

def w633154 : Prop := w064521 fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  ∀ (E : v211053 k F) (E' : v211053 k' F'),
    (∀ (P : w877358 k F) (P' : w877358 k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P) →
    (∀ P' : w877358 k' F', (∀ P : w877358 k F, P'.R.comap (algebraMap F F') ≠ P.R) → E' P' = 0) →
    Module.finrank k' (w169090 k' E') = Module.finrank k (w169090 k E)

def w980246 : Prop := w064521 fun k F k' F' _ _ _ _ _ _ _ _ _ _ _ =>
  (∀ D : Derivation k F F, ∃ D' : Derivation k' F' F',
      ∀ f, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
  ∀ (a : Derivation ℤ F F) (a' : Derivation ℤ k' k') (b : Derivation ℤ k k),
    (∀ c : k, a (algebraMap k F c) = algebraMap k F (b c)) →
    (∀ c : k, a' (algebraMap k k' c) = algebraMap k k' (b c)) →
    ∃ A : Derivation ℤ F' F', (∀ f, A (algebraMap F F' f) = algebraMap F F' (a f)) ∧
      ∀ c, A (algebraMap k' F' c) = algebraMap k' F' (a' c)

def w387124 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [w030724 k F] (φ : w205338 k F F') (P : w877358 k F) (f : F),
    (P.v412612 φ).v121985 (φ.σ f) = P.v121985 f ∧ (P.v412612 φ).val (φ.σ f) = φ.τ (P.val f)

def w822599 : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F]
  [Algebra k F'] [w030724 k F], w205338 k F F' → w030724 k F' ∧ w236986 k F' = w236986 k F


def w742985 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F) (P : w877358 k F) (z : F), P.v121985 z = 1 → Φ.K P = -P.v121985 (Φ.D z)

def w319716 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [w030724 k F],
  w030724 k E

def w995632 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (L : IntermediateField k F), L ≠ ⊥ → w030724 k L ∧ FiniteDimensional L F

def w714992 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F) (P : w877358 k F) (f g : F) (c : k),
    Φ.v163401 P (f + g) = Φ.v163401 P f + Φ.v163401 P g ∧ Φ.v163401 P (algebraMap k F c * f) = c * Φ.v163401 P f

def w606801 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F) (P : w877358 k F) (f : F), P.v494659 (-(Φ.K P)) f → Φ.v163401 P f = 0

def w185374 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (Φ : Frame k F) (P : w877358 k F) (z f : F), P.v121985 z = 1 → P.v494659 (-(Φ.K P) - 1) f →
    Φ.v163401 P f = P.val (f * z / Φ.D z)

def w899874 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (E : v211053 k F), E.v957260 < 0 → w169090 k E = ⊥

def w536477 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (E : v211053 k F), 2 * (w236986 k F : ℤ) - 2 < E.v957260 →
    (Module.finrank k (w169090 k E) : ℤ) = E.v957260 + 1 - w236986 k F

def w754131 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (E : v211053 k F) (P : w877358 k F), 2 * (w236986 k F : ℤ) ≤ E.v957260 →
    Module.finrank k (w169090 k (E - Finsupp.single P 1)) + 1 = Module.finrank k (w169090 k E)

def w706874 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (E : v211053 k F), 0 ≤ E.v957260 → (Module.finrank k (w169090 k E) : ℤ) ≤ E.v957260 + 1

def w387572 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (P Q : w877358 k F), w236986 k F = 0 → P ≠ Q →
    ∃ x : F, P.v121985 x = 1 ∧ Q.v121985 x = -1 ∧ (∀ R : w877358 k F, R ≠ P → R ≠ Q → R.v121985 x = 0) ∧
      IntermediateField.adjoin k {x} = ⊤

def w128487 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F]
  (A B : v211053 k F) (s t : F), s ∈ w169090 k A → t ∈ w169090 k A → s ≠ 0 → t ≠ 0 →
    (∀ P : w877358 k F, P.v121985 s + A P = 0 ∨ P.v121985 t + A P = 0) →
    2 * (w236986 k F : ℤ) - 2 < (B - A).v957260 →
    ∀ f ∈ w169090 k (A + B), ∃ u ∈ w169090 k B, ∃ v ∈ w169090 k B, f = s * u + t * v

def w820609 : Prop := ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [FiniteDimensional F E] [w030724 k F]
  [w030724 k E] (D : v211053 k F) (D' : v211053 k E),
    (∀ Q : w877358 k E, D' Q = (Q.w444202 F : ℤ) * D (Q.v746011 F)) →
    ∀ f : F, algebraMap F E f ∈ w169090 k D' ↔ f ∈ w169090 k D

def w028019 : Prop := ∀ (K L : Type) [Field K] [Field L] [CharZero K] [Algebra K L]
  [Algebra.IsAlgebraic K L] (a : Derivation ℤ K K),
    ∃! A : Derivation ℤ L L, ∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)

def w796879 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (x : L),
  Transcendental K x → IntermediateField.adjoin K {x} = ⊤ →
    ∀ (a : Derivation ℤ K K) (y : L), ∃ A : Derivation ℤ L L,
      (∀ c : K, A (algebraMap K L c) = algebraMap K L (a c)) ∧ A x = y

structure w325526 : Prop where
  w633397 : w458836
  w252861 : w290944
  w041664 : w620385
  w130204 : w420554
  w477299 : w478370
  w701526 : w424825
  w907986 : w660009
  w962636 : w465028
  w596665 : w666434
  w807625 : w419132
  w438562 : w653838
  w348956 : w540610
  w302471 : w259040
  w581873 : w246001
  w335429 : w312677
  w263489 : w870793
  w350606 : w407845
  w847817 : w489125
  w025836 : w731014
  w695463 : w503973
  w604795 : w402676
  w368870 : w573024
  w078483 : w491458
  w250432 : w054896
  w155977 : w457985
  w414093 : w099935
  w353015 : w542194
  w055158 : v610620
  w160688 : w014210
  w803016 : w056772
  w923216 : w971805
  w565501 : w898008
  w145569 : w970130
  w189089 : w294393
  w454560 : w082313
  w706487 : w012624
  inertia : v891957
  w409667 : w619956
  w482381 : w544233
  w592436 : w530961
  w521761 : w497578
  w240985 : w921352
  w680357 : w663416
  w318391 : w287096
  w924419 : w633154
  w344384 : w980246
  w716734 : w387124
  w415979 : w822599
  w381394 : w742985
  w937237 : w319716
  w603287 : w995632
  w848692 : w714992
  w921809 : w606801
  w359461 : w185374
  w171880 : w899874
  w556807 : w536477
  w905596 : w754131
  w470990 : w706874
  w638338 : w387572
  w954981 : w128487
  w752567 : w820609
  w890302 : w028019
  w661467 : w796879

end w439130.w902588
