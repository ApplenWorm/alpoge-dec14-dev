import P.M76473

noncomputable section
namespace w439130.w285463
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def w094155 {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1)) A := (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p f i)).det

def w251316 (δ : Derivation A B B) : Prop := ∃ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
  ∀ p, δ (aeval P.val p) = aeval P.val (w094155 P.relation p)

def w300133 (δ : Derivation A B B) : Prop := Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range δ))

end

section
variable {X T : Scheme.{0}} [IsIntegral X]

def w784698 (y : X) (f : X.functionField) : Prop := f ≠ 0 ∧ f ∈ w461946 y ∧ f⁻¹ ∈ w461946 y

def v230335 {L : Type} [Field L] (p : Spec (.of L) ⟶ X) (f : X.functionField) (z : L) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

def w012146 {n : ℕ} (y : X) (s : Fin n → X.functionField) (u : X.functionField) : Prop :=
  (∀ i, u * s i ∈ w461946 y) ∧ ∃ i, w784698 y (u * s i)

def v720516 {L : Type} [Field L] {n : ℕ} (p : Spec (.of L) ⟶ X) (s : Fin n → X.functionField) (a : Fin n → L) : Prop :=
  a ≠ 0 ∧ ∃ u, ∀ i, v230335 p (u * s i) (a i)

def w507382 (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ y, ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField),
  π y ∈ V ∧ (∀ z, π z ∈ V → s / c z ^ m ∈ w461946 z) ∧ w784698 y (s / c y ^ m)

def v381033 {n n' : ℕ} (c : X → X.functionField) (s : Fin n → X.functionField) (r : Fin n' → X.functionField)
    (k : ℕ) : Prop := ∀ y, ∃ u, w012146 y s u ∧ w012146 y r (u * c y ^ k)

def Base (π : X ⟶ T) : Type := T.presheaf.stalk (π (genericPoint X))

instance (π : X ⟶ T) : CommRing (Base π) := inferInstanceAs (CommRing (T.presheaf.stalk _))

instance (π : X ⟶ T) : Algebra (Base π) X.functionField := (π.stalkMap (genericPoint X)).hom.toAlgebra

def w290935 (π : X ⟶ T) (U : X.Opens) (θ : Ω[X.functionField⁄Base π]) : Prop := ∃ (V : T.Opens)
  (h : U ≤ π ⁻¹ᵁ V) (g : genericPoint X ∈ U), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (π.appLE V U h).hom.toAlgebra
    ∃ δ : Derivation Γ(T, V) Γ(X, U) Γ(X, U), w251316 δ ∧ w300133 δ ∧ ∀ a, D (Base π) X.functionField
      (X.presheaf.germ U _ g a) = (X.presheaf.germ U _ g (δ a) : X.functionField) • θ

end

structure w919280 : Type 1 where
  X : Scheme.{0}
  T : Scheme.{0}
  π : X ⟶ T
  b : T ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper π]
  [w442472 : IsProper b]
  [connected : GeometricallyConnected π]
  θ : Ω[X.functionField⁄Base π]
  ne : θ ≠ 0
  c : X → X.functionField
  w667821 : ∀ y, ∃ U e, y ∈ U ∧ w290935 π U (e • θ) ∧ ∀ z ∈ U, w784698 z (e / c z)

def w606679 {X T : Scheme.{0}} (π : X ⟶ T) : Prop := ∀ (K : Type) [Field K] (C : w285463 K),
  {t : Spec (.of K) ⟶ T | ∃ i : C.X ⟶ X, IsPullback i C.hom π t}.Finite

namespace w919280
attribute [instance] integral proper w442472 connected
variable (Φ : w919280) {n n' : ℕ} (s : Fin n → Φ.X.functionField) (r : Fin n' → Φ.X.functionField) (k : ℕ)

def w834680 (g d : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : w285463 F) (x : C.v294081) (C' : w285463 E) (p : C'.X ⟶ C.X) (x' : C'.v294081) S
  (t : Spec (.of E) ⟶ Φ.T) (i : C'.X ⟶ Φ.X) a b, finrank ℚ F ≤ d → C.w236986 = g → C.w392824 S → v624124 p →
  p x'.v903378 = x.v903378 → IsPullback i C'.hom Φ.π t → v720516 (x'.1 ≫ i) s a → v720516 (x'.1 ≫ i) r b →
    logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end w919280

def w106822 (g : ℕ) : Prop := ∀ (Φ : w919280) (n n' : ℕ) (s : Fin n → Φ.X.functionField)
  (r : Fin n' → Φ.X.functionField) (k : ℕ), w507382 Φ.π Φ.c → w606679 Φ.π → 0 < k →
    v381033 Φ.c s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.w834680 s r k g d ε B

def w780533 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (L : Type) [Field L] (n : ℕ) (p : Spec (.of L) ⟶ X)
  (s : Fin n → X.functionField), ((∃ a, v720516 p s a) ↔ ∃ u, w012146 (p (IsLocalRing.closedPoint L)) s u) ∧
    ∀ a a', v720516 p s a → v720516 p s a' → ∃ l : Lˣ, a' = l • a

def w005952 : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B],
  (∀ (n : ℕ) (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)), ∃ δ : Derivation A B B,
    ∀ p, δ (aeval P.val p) = aeval P.val (w094155 P.relation p)) ∧
  ∀ δ δ' : Derivation A B B, w251316 δ → w251316 δ' → ∃ a : B, δ' = a • δ

abbrev w364763 {A : Type} [CommRing A] (f : MvPolynomial (Fin 2) A) : Type := MvPolynomial (Fin 2) A ⧸ Ideal.span {f}

def w815387 : Prop := (∀ (A : Type) [CommRing A] (a : A) (f : MvPolynomial (Fin 2) A), f = .X 0 * .X 1 - C a →
  ∃ δ : Derivation A (w364763 f) (w364763 f), w251316 δ ∧ w300133 δ ∧
    (Ideal.span (Set.range δ) = ⊤ ↔ IsUnit a)) ∧ ∀ f : MvPolynomial (Fin 2) ℚ, f = .X 0 ^ 2 - .X 1 ^ 3 →
      ∃ δ : Derivation ℚ (w364763 f) (w364763 f), w251316 δ ∧ ¬ w300133 δ

def w693808 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F), 0 < C.w236986 →
  ∃ (Φ : w919280) (t : Spec (.of F) ⟶ Φ.T) (i : C.X ⟶ Φ.X) (n : ℕ) (s : Fin n → Φ.X.functionField) (k : ℕ),
    w507382 Φ.π Φ.c ∧ w606679 Φ.π ∧ IsPullback i C.hom Φ.π t ∧ 0 < k ∧ v381033 Φ.c s ![1] k

def w486150 {E L : Type} [Field E] [Field L] [Algebra E L] (n : ℕ) (z : Fin 2 → L)
    (G : MvPolynomial (Fin 2) E) : Prop :=
  IntermediateField.adjoin E (Set.range z) = ⊤ ∧ G ≠ 0 ∧ aeval z G = 0 ∧ G.totalDegree ≤ n

def w338772 {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E) : ℝ :=
  ∑ m ∈ G.support, logHeight₁ (G.coeff m)

def w544339 (g : ℕ) : Prop := ∀ d : ℕ, ∃ (n : ℕ) (A : ℝ), ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F)
  S, finrank ℚ F ≤ d → C.w236986 = g → C.w392824 S → ∃ z : Fin 2 → C.field, ∃ G : MvPolynomial (Fin 2) F,
    w486150 n z G ∧ w338772 G ≤ bound S A A A

def w858930 : Prop := ∀ g : ℕ, (∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, w944474 g 0 d (1 + ε) (1 + ε) B) →
  w544339 g → w106822 g

end w439130.w285463
