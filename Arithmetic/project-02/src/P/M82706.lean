import P.M50522
import P.M19765

noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory w285463
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure w566097 : Prop where
  w395860 : w731238
  centre : w285463.w615998
  sections : w285463.v768034
  w345368 : w093951
  w144733 : w374779
  w110899 : w899582
  powers : w177257
  w290114 : w203065
  w346957 : w281528
  standard : w508443
  w558289 : w654132
  w012388 : w505700
  rank : v861911.v589840
  cramer : v861911.w199437
  w182433 : v861911.w633263
  w683356 : w262670
  w386139 : v775441
  branch : w285463.v782116
  w364208 : w823593
  w970523 : w530510
  w079076 : v861911.w615504
  embed : v861911.w271448
  w438060 : v861911.v603435
  w876370 : w005952
  w592527 : v861911.w246068
  w225687 : v861911.w189488
  w379557 : v861911.w795906
  restrict : v861911.v476997
  w784471 : v861911.w229091
  w212599 : v861911.w390374

section
variable {E K : Type} [Field E] [Field K] [Algebra E K]

def w903915 (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → K) (t : K) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : v106995 K σ // χ.1 t = T}, ‖∑ j, c j * χ.1.1 (s j)‖ₑ ^ (2 / m : ℝ)

variable [NumberField E]

def v142819 (v : FinitePlace E) : ValuationSubring E := (v.maximalIdeal.valuation E).valuationSubring

end

def w181440 (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, N (γ k) ^ (m / 2 : ℝ)

def index {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (M : Submodule R V) {n : ℕ} (s : Fin n → V) : ℕ :=
  (Submodule.span R (.range s)).toAddSubgroup.relIndex M.toAddSubgroup

structure w862952 (m : ℕ) {n : ℕ} (N : (Fin n → ℂ) → ℝ≥0∞) : Prop where
  finite : ∀ c, N c < ⊤
  continuous : Continuous N
  pos : ∀ c ≠ 0, 0 < N c
  smul : ∀ (a : ℂ) c, N (a • c) = ‖a‖ₑ ^ (2 / m : ℝ) * N c

def w968477 (P : ∀ {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K], Derivation E K K → K → ℕ → Prop) :
    Prop := w403514 fun E K _ _ _ _ => ∀ (d : Derivation E K K) (t : K) (m : ℕ), Transcendental E t → d t = 1 →
  (∀ u, D E K u = d u • D E K t) → 0 < m → P d t m

def w114477 (P : ∀ {E K L K' : Type} [Field E] [NumberField E] [Field K] [Field L] [NumberField L] [Field K']
    [Algebra E K] [Algebra E L] [Algebra K K'] [Algebra L K'], Derivation E K K → Derivation L K' K' → K → ℕ → Prop) :
    Prop := w968477 fun {E K} _ _ _ _ d t m => ∀ (L K' : Type) [Field L] [NumberField L] [Field K'] [Algebra E L]
  [Algebra K K'] [Algebra L K'] [Algebra E K'] [IsScalarTower E K K'] [IsScalarTower E L K'] (d' : Derivation L K' K'),
  IntermediateField.adjoin L (Set.range (algebraMap K K')) = ⊤ → (∀ a, d' (algebraMap K K' a) = algebraMap K K' (d a)) →
  (∀ u, D L K' u = d' u • D L K' (algebraMap K K' t)) → P d d' t m

def w357613 (P : ∀ {E A : Type} [Field E] [NumberField E] [CommRing A] [Algebra A E] (C : w285463 E)
    [Algebra A C.field] {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of A)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (E A : Type) [Field E]
  [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E] [IsFractionRing A E] (C : w285463 E)
  [Algebra A C.field] [IsScalarTower A E C.field] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳),
    w887255 C f i → P C f i

def Integral : Prop := w357613 fun {E A} _ _ _ _ C _ {𝒳} f i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  i (genericPoint C.X) = genericPoint 𝒳 ∧ (∀ a, e (v996365 f a) = algebraMap A C.field a) ∧
    (∀ U g h a, e (𝒳.presheaf.germ U _ g a) = v243971 C i U h a) ∧ (∀ x φ, e φ ∈ w461946 x ↔ φ ∈ w461946 (i x)) ∧
      ∀ y, y ∈ Set.range i ↔ (f y).asIdeal = ⊥

def v748001 : Prop := w357613 fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U : 𝒳 → 𝒳.Opens, (∀ y, y ∈ U y) → ∃ (n : ℕ)
  (y : Fin n → 𝒳), ∀ W : ValuationSubring C.field, w285463.Over A W → ∃ j, ∀ h a, v243971 C i (U (y j)) h a ∈ W

def w660845 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : w285463 E) (a : ℝ≥0) (σ : E →+* ℂ) (m n : ℕ)
  (s : Fin n → C.field) t c, Transcendental E t → v950772 C a σ m s t c = a * w903915 σ m s t c

def w874743 : Prop := ∀ (E : Type) [Field E] [NumberField E], (∀ (v : FinitePlace E) a, a ∈ v142819 v ↔ v a ≤ 1) ∧
  ∀ O : ValuationSubring E, O ≠ ⊤ ↔ ∃ v, v142819 v = O

def w400208 : Prop := w114477 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (N : Fin n → Submodule (𝓞 E) K)
  (O : ValuationSubring L) (φ : K'), (∀ i, φ ∈ Submodule.span O (algebraMap K K' '' N i)) →
    φ ∈ Submodule.span O (algebraMap K K' '' (⨅ i, N i : Submodule (𝓞 E) K))

def v185394 : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (n : ℕ)
  (s : Fin n → K), M.FG → LinearIndependent E s → (∀ j, s j ∈ M) → (M : Set K) ⊆ Submodule.span E (.range s) →
    index M s ≠ 0 ∧ ∃ β : FinitePlace E → Matrix (Fin n) (Fin n) E, (∀ v, (β v).det ≠ 0 ∧
      Submodule.span (v142819 v) (.range fun i => ∑ j, β v i j • s j) = Submodule.span (v142819 v) (M : Set K)) ∧
      {v : FinitePlace E | v (β v).det ≠ 1}.Finite ∧ ∑ᶠ v : FinitePlace E, Real.log (v (β v).det) = Real.log (index M s)

def v224389 : Prop := ∀ (E M : Type) [Field E] [NumberField E] [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M]
  [IsTorsionFree (𝓞 E) M] (n : ℕ) (ξ : Fin n → M), finrank (𝓞 E) M = n → LinearIndependent (𝓞 E) ξ →
    w559686 (𝓞 E) ξ = Nat.card (M ⧸ Submodule.span (𝓞 E) (.range ξ))

def w305004 : Prop := w968477 fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) φ, (∀ W : ValuationSubring K,
  w285463.Over E W → φ • v440608 E m (D E K t) ∈ w108540 E m (W : Set K)) → w588337 σ m φ t < ⊤

def w712526 : Prop := w968477 fun {E K} _ _ _ _ _ t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, w903915 σ m s t (fun j => σ (c j)) = w588337 σ m (∑ j, c j • s j) t) ∧
  (∀ c, w903915 (ComplexEmbedding.conjugate σ) m s t (star c) = w903915 σ m s t c) ∧
    (LinearIndependent E s → (∀ j, w588337 σ m (s j) t < ⊤) → w862952 m (w903915 σ m s t))

def w193962 : Prop := ∀ (m n : ℕ) (N : (Fin n → ℂ) → ℝ≥0∞), 0 < m → w862952 m N → 0 < w181440 m N ∧ w181440 m N < ⊤ ∧
  (∀ a : ℝ≥0, 0 < a → w181440 m (fun c => a * N c) = a ^ (n * m / 2 : ℝ) * w181440 m N) ∧
  w181440 m (fun c => N (star c)) = w181440 m N ∧
  (∀ γ : Matrix (Fin n) (Fin n) ℂ, γ.det ≠ 0 → (∀ k, N (γ k) ≤ 1) → Real.log ‖γ.det‖ ≤ -Real.log (w181440 m N).toReal) ∧
  ∀ (L : Type) [Field L] (τ : L →+* ℂ), (∃ i : L, i ^ 2 = -1) → ∀ ε > (0 : ℝ), ∃ γ : Matrix (Fin n) (Fin n) L,
    γ.det ≠ 0 ∧ (∀ k, N (fun j => τ (γ k j)) ≤ 1) ∧ -Real.log (w181440 m N).toReal ≤ Real.log ‖τ γ.det‖ + ε

def v992012 : Prop := w403514 fun E K _ _ _ _ => ∀ (M : Submodule (𝓞 E) K) (S T : Finset K),
  (M : Set K) ⊆ Submodule.span E (S : Set K) →
  (∀ φ ∈ M, ∀ W : ValuationSubring K, w285463.Over (𝓞 E) W → ∃ e ∈ T, ∃ c ∈ W, φ = c * e) → M.FG

def w266345 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (q : Ideal B) (b : A) : Prop := ∃ (B' : Type)
  (_ : CommRing B') (u : B →+* B') (v : w907624 b →+* B') (q' : Ideal B'), u.Etale ∧ v.Etale ∧
    u.comp (algebraMap A B) = v.comp (algebraMap A _) ∧ q'.IsPrime ∧ q'.comap u = q ∧
      ∀ j, v (Ideal.Quotient.mk _ (MvPolynomial.X j)) ∈ q'

def w450933 (P : ∀ (A : Type) {A' B : Type} [CommRing A] [CommRing A'] [CommRing B] [Algebra A B] [Algebra A' B],
    Derivation A' B B → Ideal B → Prop) : Prop := ∀ (A A' B : Type) [CommRing A] [IsDedekindDomain A] [CommRing A']
  [CommRing B] [Algebra A A'] [Algebra A B] [Algebra A' B] [IsScalarTower A A' B] [Algebra.Etale A A']
  (δ : Derivation A' B B) (q : Ideal B), q.IsPrime → w300133 δ → P A δ q

def w802590 : Prop := w450933 fun A {_ B} _ _ _ _ _ δ q => ∀ b : A, b ≠ 0 → w266345 q b → (∀ x, δ x ∈ q) ∧
  ∀ a : A, (∃ s ∉ q, s * algebraMap A B a ∈ Ideal.span (.range δ)) ↔ ∃ c, algebraMap A B c ∉ q ∧ b ∣ c * a

def w615009 : Prop := w450933 fun A {_ B} _ _ _ _ _ δ q => w251316 δ → (∀ x, δ x ∈ q) →
  (∃ c : A, c ≠ 0 ∧ algebraMap A B c ∈ Ideal.span (.range δ)) → ∀ π ∈ q.comap (algebraMap A B),
    π ∉ q.comap (algebraMap A B) ^ 2 → ∃ m, w266345 q (π ^ m)

def w815941 : Prop := ∀ (A : Type) [CommRing A] (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (U : 𝒳.Opens)
  (hU : IsAffineOpen U) [Algebra A Γ(𝒳, U)] (y : U) (b : A), hU.fromSpec ≫ f = spec (algebraMap A Γ(𝒳, U)) →
    (v599059 f y b ↔ w266345 (hU.primeIdealOf y).asIdeal b)

def v947285 : Prop := ∀ (T 𝒳 : Scheme.{0}) [IsIntegral 𝒳] (f : 𝒳 ⟶ T) U U' θ θ' (y : 𝒳), w290935 f U θ →
  w290935 f U' θ' → y ∈ U → y ∈ U' → (∃ a, D (Base f) 𝒳.functionField a ≠ 0) → ∃ c, w784698 y c ∧ θ = c • θ'

def w623673 : Prop := w357613 fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ U δ, w449565 f U δ → ∀ y ∈ U,
  ((f.stalkMap y).hom.FormallySmooth ↔ ∃ a, y ∈ 𝒳.basicOpen (δ a)) ∧ ((f y).asIdeal = ⊥ → ∃ a, y ∈ 𝒳.basicOpen (δ a))

def v819083 : Prop := w357613 fun {E A} _ _ _ _ C _ {𝒳} f i => ∀ (k : Type) [Field k] (o : Spec (.of k) ⟶ Spec (.of A))
  (P : PrimeSpectrum A), v861911.v586620 o = P → ∃ e : {p : Spec (.of k) ⟶ 𝒳 // p ≫ f = o ∧ ¬(f.stalkMap (v861911.v586620 p)).hom.FormallySmooth} ↪
    v617641 f P.asIdeal, ∀ p, v861911.v586620 (e p).1.1 = v861911.v586620 p.1

def w524463 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : w285463 E) (𝒳 : Scheme.{0})
  (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 E)), v776336 C f i →
    ∃ (𝒴 : Scheme.{0}) (g : 𝒴 ⟶ Spec (.of (v349236 l))) (j : C.X ⟶ 𝒴)
      (e : v617641 f l.asIdeal ↪ v617641 g (IsLocalRing.maximalIdeal _)), v776336 C g j ∧ ∀ q, (e q).1.2 = q.1.2

def w938748 : Prop := w874743
def w955533 : Prop := w566097 → w874743 → w400208
def w140933 : Prop := w874743 → v185394
def w763101 : Prop := w874743 → v185394 → v224389
def w959243 : Prop := w566097 → v992012
def w374559 : Prop := w193962
def w484258 : Prop := w566097 → w305004
def w555352 : Prop := w566097 → w712526
def w222616 : Prop := w566097 → w660845
def w580259 : Prop := w815941
def w900575 : Prop := w566097 → Integral → w623673
def w777837 : Prop := w566097 → Integral → w623673 → w802590 → w615009 → w815941 → w815387
def w815939 : Prop := w566097 → Integral → w815387 → v819083
def w062755 : Prop := w566097 → Integral → w623673 → v947285 → w524463

end w439130.w893729.w052580
