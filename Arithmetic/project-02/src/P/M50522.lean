import P.M80946

noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory w285463
open scoped ENNReal NNReal TensorProduct

def w449565 {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (U : 𝒳.Opens) (δ : Γ(𝒳, U) → Γ(𝒳, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(𝒳, U) Γ(𝒳, U), (∀ a, d a = δ a) ∧ w251316 d ∧ w300133 d

section
variable {E : Type} [Field E] (C : w285463 E)

def v243971 {𝒳 : Scheme.{0}} (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U) : Γ(𝒳, U) →+* C.field :=
  (i.app U ≫ C.X.presheaf.germ _ _ h).hom

structure w887255 {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) :
    Prop where
  fibre : IsPullback i C.hom f (Spec.map (CommRingCat.ofHom (algebraMap R E)))
  proper : IsProper f
  flat : Flat f
  reduced : GeometricallyReduced f
  nodes : ∀ y, ∃ U δ, y ∈ U ∧ w449565 f U δ

def w153433 {𝒳 T : Scheme.{0}} (f : 𝒳 ⟶ T) (i : C.X ⟶ 𝒳) (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
    (ϑ : Ω[C.field⁄E]) : Prop :=
  ∃ δ, w449565 f U δ ∧ ∀ a, D E C.field (v243971 C i U h a) = v243971 C i U h (δ a) • ϑ

def v776336 {R : Type} [CommRing R] [Algebra R E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of R)) (i : C.X ⟶ 𝒳) : Prop :=
  w887255 C f i ∧ ∀ y, ∃ n > 0, ∃ (ω : ⨂[C.field]^n Ω[C.field⁄E]) (W : 𝒳.Opens), y ∈ W ∧ IsAffineOpen W ∧
    ∀ U h ϑ, w153433 C f i U h ϑ → ∃ a, ω = v243971 C i U h a • v440608 E n ϑ ∧ U ⊓ W = 𝒳.basicOpen a

def v950772 (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) (c : Fin n → ℂ) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × (Fin n → ℂ) // q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧
    w271602 q.1 t T ∧ ∀ j, w271602 q.1 (s j) (q.2 j)}, ‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)

def w496185 (a : ℝ≥0) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.field) (t : C.field) : ℝ≥0∞ :=
  ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, v950772 C a σ m s t (γ k) ^ (m / 2 : ℝ)

variable [NumberField E] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ)

def v019152 : Submodule (𝓞 E) (⨂[C.field]^m Ω[C.field⁄E]) := ⨅ (U : 𝒳.Opens) (h : genericPoint C.X ∈ i ⁻¹ᵁ U)
  (ϑ : Ω[C.field⁄E]) (_ : w153433 C f i U h ϑ), .span (𝓞 E) (.range fun a => v243971 C i U h a • v440608 E m ϑ)

structure w012146 {n : ℕ} (ξ : Fin n → v019152 C f i m) (s : Fin n → C.field) (t : C.field) : Prop where
  rank : finrank (𝓞 E) (v019152 C f i m) = n
  independent : LinearIndependent (𝓞 E) ξ
  coordinate : Transcendental E t
  eq : ∀ j, (ξ j).1 = s j • v440608 E m (D E _ t)

end

def w559686 (R : Type) {M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (ξ : Fin n → M) : ℕ :=
  Nat.card (⋀[R]^n M ⧸ Submodule.span R {exteriorPower.ιMulti R n ξ})

def w885298 {E : Type} [Field E] [NumberField E] (C : w285463 E) {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
    {i : C.X ⟶ 𝒳} {m n : ℕ} (a : ℝ≥0) (ξ : Fin n → v019152 C f i m) (s : Fin n → C.field) (t : C.field) : ℝ :=
  Real.log (w559686 (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (w496185 C a σ m s t).toReal

def w944772 (P : ∀ {E : Type} [Field E] [NumberField E] (C : w285463 E) {𝒳 : Scheme.{0}}
    (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C.X ⟶ 𝒳) (_ : ℕ), Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E]
  (C : w285463 E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C.X ⟶ 𝒳) (m : ℕ), w887255 C f i → 0 < m →
    P C f i m

def w489971 : Prop := w944772 fun {E} _ _ C {𝒳} f i m =>
  (∀ U δ, w449565 f U δ → U ≠ ⊥ → ∃ h, Function.Injective (v243971 C i U h) ∧ ∃! ϑ : Ω[C.field⁄E],
    ∀ a, D E C.field (v243971 C i U h a) = v243971 C i U h (δ a) • ϑ) ∧
  (∀ ω, ω ∈ v019152 C f i m ↔ ∀ U h ϑ, w153433 C f i U h ϑ → ∃ a, ω = v243971 C i U h a • v440608 E m ϑ) ∧
  (∀ ω, ω ∈ v019152 C f i m ↔ ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ w153433 C f i U h ϑ ∧ ω = v243971 C i U h a • v440608 E m ϑ) ∧
  Module.Finite (𝓞 E) (v019152 C f i m) ∧ Submodule.span E (v019152 C f i m : Set _) = C.w112251 ∅ m

def w814609 : Prop := w944772 fun {E} _ _ C _ f i m =>
  (∀ t, Transcendental E t → ∃ (n : ℕ) (ξ : Fin n → v019152 C f i m) (s : Fin n → C.field), w012146 C f i m ξ s t) ∧
  ∀ (n : ℕ) (ξ : Fin n → v019152 C f i m) s t (a : ℝ≥0), w012146 C f i m ξ s t → 0 < a →
    w559686 (𝓞 E) ξ ≠ 0 ∧ w559686 (𝓞 E) ξ = Nat.card (v019152 C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) ∧
    (∀ σ, 0 < w496185 C a σ m s t ∧ w496185 C a σ m s t < ⊤ ∧
      ∀ c ≠ 0, 0 < v950772 C a σ m s t c ∧ v950772 C a σ m s t c < ⊤) ∧
    (∀ σ (c : Fin n → E), v950772 C a σ m s t (fun j => σ (c j)) = a * C.v296260 σ m (∑ j, c j • s j) t) ∧
    ∀ (w005195 : Fin n → v019152 C f i m) s' t', w012146 C f i m w005195 s' t' →
      w885298 C 1 w005195 s' t' = w885298 C a ξ s t + finrank ℚ E * (n * m / 2 * Real.log a)

abbrev w907624 {A : Type} [CommRing A] (b : A) : Type := w364763 (.X 0 * .X 1 - .C b)

def v599059 {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (y : 𝒳) (b : A) : Prop :=
  ∃ (Y : Scheme.{0}) (u : Y ⟶ 𝒳) (v : Y ⟶ Spec (.of (w907624 b))) (z : Y), Etale u ∧ Etale v ∧
    u ≫ f = v ≫ Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ u z = y ∧
      ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ (v z).asIdeal

section
variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A)

def w449344 (y : 𝒳) (m : ℕ) : Prop := ∃ π ∈ P, π ∉ P ^ 2 ∧ v599059 f y (π ^ m)

def v617641 [P.IsPrime] : Type := {q : (Spec (.of (AlgebraicClosure P.ResidueField)) ⟶ 𝒳) × ℕ //
  q.1 ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A _)) ∧ w449344 f P (q.1 (IsLocalRing.closedPoint _)) q.2}

end

def w815387 : Prop := ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
  [IsFractionRing A E] (C : w285463 E) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of A)) (i : C.X ⟶ 𝒳), w887255 C f i →
    (∀ y, (¬(f.stalkMap y).hom.FormallySmooth ↔ ∃ m, w449344 f (f y).asIdeal y m) ∧
      ∀ m, w449344 f (f y).asIdeal y m → 0 < m ∧ (∀ m', w449344 f (f y).asIdeal y m' → m' = m) ∧
        ∀ π ∈ (f y).asIdeal, π ∉ (f y).asIdeal ^ 2 → v599059 f y (π ^ m)) ∧
    Finite (Σ P : PrimeSpectrum A, v617641 f P.asIdeal)

section
variable {F : Type} [Field F] [NumberField F] (C : w285463 F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

abbrev v349236 : Type := (l.valuation F).valuationSubring

def v885041 : ℕ∞ := ⨅ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (v349236 l))) (i : C.X ⟶ 𝒳) (_ : w887255 C f i),
  ENat.card (v617641 f (IsLocalRing.maximalIdeal _))

def w687699 (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)

def v918804 : ℝ := sInf (insert (2 * C.w236986 - 2 : ℝ) {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (v349236 l)))
  (i : C.X ⟶ 𝒳), w887255 C f i ∧ r = w687699 C.w236986 (∑ᶠ q : v617641 f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))})

def w848343 (m : ℕ) : Prop := ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (v349236 l))) (i : C.X ⟶ 𝒳),
  v776336 C f i ∧ ∀ q : v617641 f (IsLocalRing.maximalIdeal _), m ≤ q.1.2

def w579827 {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 F))) : ℝ := ∑ᶠ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
  ∑ᶠ q : v617641 f P.asIdeal, q.1.2 * Real.log (Ideal.absNorm P.asIdeal)

end

end w439130.w893729.w052580
