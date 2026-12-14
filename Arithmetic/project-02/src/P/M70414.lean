import P.M80946

noncomputable section
namespace w439130.w285463
open CategoryTheory AlgebraicGeometry Module NumberField Height

def w440953 {X T : Scheme.{0}} [IsIntegral X] (π : X ⟶ T) (c : X → X.functionField) : Prop := ∀ (O : X.Opens), ∀ y ∈ O,
  ∃ m > 0, ∃ (V : T.Opens) (s : X.functionField), π y ∈ V ∧ w784698 y (s / c y ^ m) ∧
    ∀ z, π z ∈ V → s / c z ^ m ∈ w461946 z ∧ (w784698 z (s / c z ^ m) → z ∈ O)

structure w945100 : Type 1 extends w919280 where
  Z : Scheme.{0}
  z : Z ⟶ X
  [closed : IsClosedImmersion z]
  [etale : Etale (z ≫ π)]
  f : X → X.functionField
  w399135 : ∀ y, ∃ (U : X.affineOpens) (h : genericPoint X ∈ U.1) (a : Γ(X, U.1)), y ∈ U.1 ∧
    z.ker.ideal U = Ideal.span {a} ∧ ∀ w ∈ U.1, w784698 w ((X.presheaf.germ U.1 _ h a : X.functionField) / f w)

structure Pair.v265048 {F : Type} [Field F] (P : Pair F) (E : Type) [Field E] [Algebra F E] (n : ℕ) : Type 1 where
  C : w285463 E
  p : C.X ⟶ P.C.X
  x : C.v294081
  y : Fin n → C.v294081
  change : v624124 p
  point : p x.v903378 = P.x.v903378
  injective : Function.Injective y
  divisor : p ⁻¹' P.Δ = Set.range fun j => (y j).v903378

def w373748 (g n d : ℕ) (Q : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {P : Pair F}, P.v265048 E n → Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F)) → Prop) : Prop := ∀ (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (P : Pair F) (σ : P.v265048 E n) S,
    finrank ℚ F ≤ d → P.C.w236986 = g → P.w392824 S → Q σ S

namespace w945100
attribute [instance] closed etale
variable (Φ : w945100)

def v222264 (y : Φ.X) : Φ.X.functionField := Φ.c y / Φ.f y

def w606679 (n : ℕ) : Prop := ∀ (K : Type) [Field K] (C : w285463 K) (x : C.v294081) (y : Fin n → C.v294081),
  Function.Injective y → x ∉ Set.range y → {q : Spec (.of K) ⟶ Φ.X | ∃ i : C.X ⟶ Φ.X, IsPullback i C.hom Φ.π (q ≫ Φ.π) ∧
    x.1 ≫ i = q ∧ ∀ j, i (y j).v903378 ∈ Set.range Φ.z}.Finite

def w834680 {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k g n d : ℕ) (ε B : ℝ) :
    Prop := w373748 g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ (t : Spec (.of E) ⟶ Φ.T) (i : σ.C.X ⟶ Φ.X) a b,
    IsPullback i σ.C.hom Φ.π t → i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ → v720516 (σ.x.1 ≫ i) s a → v720516 (σ.x.1 ≫ i) r b →
      logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B

end w945100

def w569122 (g n : ℕ) : Prop := ∀ (Φ : w945100) (ν ν' : ℕ) (s : Fin ν → Φ.X.functionField)
  (r : Fin ν' → Φ.X.functionField) (k : ℕ), w440953 Φ.π Φ.v222264 → Φ.w606679 n → 0 < k →
    v381033 Φ.v222264 s r k → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, Φ.w834680 s r k g n d ε B

def w665982 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (E : Type) [Field E] [NumberField E]
  [Algebra F E], (∀ n, P.v265048 E n → n = P.v838020) ∧ ∃ (E' : Type) (_ : Field E') (_ : NumberField E')
    (_ : Algebra F E') (_ : Algebra E E') (_ : IsScalarTower F E E'), Nonempty (P.v265048 E' P.v838020)

def w591278 : Prop := ∃ (Φ : w945100) (s : Fin 2 → Φ.X.functionField), w440953 Φ.π Φ.v222264 ∧
  Φ.w606679 3 ∧ v381033 Φ.v222264 s ![1] 1 ∧ ∀ a : ℚ, a ≠ 0 → a ≠ 1 → ∃ (P : Pair ℚ) (σ : P.v265048 ℚ 3) (t : _)
    (i : σ.C.X ⟶ Φ.X), P.C.w236986 = 0 ∧ IsPullback i σ.C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧
      v720516 (σ.x.1 ≫ i) s ![a, 1]

def w261524 (g n d : ℕ) (ε B : ℝ) : Prop := w373748 g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ m : ℕ, 0 < m →
  w043323 σ.x (σ.p ⁻¹' P.Δ) m (m * finrank F E * bound S (1 + ε) (1 + ε) B)

def w474908 {E : Type} [Field E] [NumberField E] {C : w285463 E} (Y : Set C.v294081) (n : ℕ) (H : ℝ) : Prop :=
  ∃ (E' L : Type) (_ : Field E') (_ : NumberField E') (_ : Field L) (_ : Algebra E E') (_ : Algebra E' L)
    (e : C.field →+* L) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) E'),
    (∀ a, e (algebraMap E _ a) = algebraMap E' L (algebraMap E E' a)) ∧ IntermediateField.adjoin E' (Set.range e) = ⊤ ∧
    w486150 n z G ∧ Transcendental E' (z 0) ∧ w338772 G ≤ finrank E E' * H ∧ ∀ y ∈ Y, ∃ W : ValuationSubring L,
      (∀ f, e f ∈ W ↔ f ∈ w461946 y.v903378) ∧
        (z 0 ∉ W ∨ ∃ a, W.valuation (z 0 - algebraMap E' L a) < 1 ∧ logHeight₁ a ≤ finrank E E' * H)

def w121363 (g n : ℕ) : Prop := ∀ d : ℕ, ∃ (N : ℕ) (A : ℝ), w373748 g n d fun {F E} _ _ _ _ _ _ σ S =>
  w474908 (insert σ.x (Set.range σ.y)) N (finrank F E * bound S A A A)

def w994111 : Prop := ∀ g n : ℕ, (∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B, w261524 g n d ε B) → w121363 g n →
  w569122 g n

def w645567 : Prop := ∀ (g n d : ℕ) (ε B : ℝ), 0 < g → w199020 g n d ε B → w261524 g n d ε (B + 4 * d)

def w961595 : Prop := ∀ n : ℕ, 2 ≤ n →
  (∀ (d : ℕ) (ε B : ℝ), w341530 n d (1 + ε) (1 + ε) B → w261524 0 n d ε (B + 4 * d)) ∧
    ((∀ d : ℕ, ∃ B, w341530 n d 2 2 B) → w121363 0 n)

def w603890 : Prop := ∀ n : ℕ, (∀ d : ℕ, ∃ B, w199020 1 n d 1 B) → w121363 1 n

def w046705 (g : ℕ) : Prop := ∀ d : ℕ, ∃ (n : ℕ) (A : ℝ), ∀ (F : Type) [Field F] [NumberField F]
  (C : w285463 F) S, finrank ℚ F ≤ d → C.w236986 = g → C.w392824 S → ∃ z : Fin 2 → C.field,
    ∃ G : MvPolynomial (Fin 2) F, w486150 n z G ∧ Irreducible G ∧ w338772 G ≤ bound S A A A

def w650663 : Prop := ∀ d n : ℕ, ∃ A : ℝ, ∀ (E : Type) [Field E] [NumberField E] (i : E →+* AlgebraicClosure ℚ)
  (G : MvPolynomial (Fin 2) E) (C : w285463 (AlgebraicClosure ℚ)) (z : Fin 2 → C.field) (a : Fin 2 → E),
  finrank ℚ E ≤ d → 2 ≤ C.w236986 → w486150 n z (G.map i) → Irreducible (G.map i) →
  Transcendental (AlgebraicClosure ℚ) (z 0) → MvPolynomial.eval a G = 0 →
    ∀ j, logHeight₁ (a j) ≤ A * (w338772 G + Real.log |(discr E : ℝ)| + 1)

def w261114 : Prop := ∀ g n : ℕ, 2 ≤ g → w046705 g → w650663 → w121363 g n

def w544282 : Prop := ∃ Φ : w919280, w507382 Φ.π Φ.c ∧ w606679 Φ.π ∧ ¬ Smooth Φ.π ∧
  ∃ (n n' : ℕ) (s : Fin n → Φ.X.functionField) (r : Fin n' → Φ.X.functionField), v381033 Φ.c s r 1

end w439130.w285463
