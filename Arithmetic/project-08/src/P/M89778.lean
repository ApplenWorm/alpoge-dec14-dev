import P.M04549

noncomputable section
namespace w439130.w285463
open w705092 CategoryTheory AlgebraicGeometry

abbrev spec {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Spec (.of B) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom f)

structure w993481 (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K) : Type 1 where
  X : Scheme.{0}
  t : X ⟶ Spec (.of R)
  a : Spec (.of (v911682 R φ)) ⟶ X
  b : Spec (.of (v911682 R φ⁻¹)) ⟶ X
  w745998 : IsOpenImmersion a
  w666647 : IsOpenImmersion b
  cover : Set.range a ∪ Set.range b = Set.univ
  w375495 : a ≫ t = spec (algebraMap R _)
  w771102 : b ≫ t = spec (algebraMap R _)
  meet : IsPullback (spec (Subalgebra.inclusion (le_sup_left (b := v911682 R φ⁻¹))).toRingHom)
    (spec (Subalgebra.inclusion (le_sup_right (a := v911682 R φ))).toRingHom) a b

def w615998 : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) [IsProper t]
  (W : ValuationSubring X.functionField), (∀ a, v996365 t a ∈ W) → ∃! x : X, w685947 W (w461946 x)

def v768034 : Prop := ∀ (R : Type) [CommRing R] (X : Scheme.{0}) [IsIntegral X] (t : X ⟶ Spec (.of R)) (U : X.Opens),
  genericPoint X ∈ U → (∀ a, v996365 t a ∈ v124024 U) ∧ (∀ f, f ∈ v124024 U ↔ ∀ x ∈ U, f ∈ w461946 x) ∧
    (IsAffineOpen U → (∀ x ∈ U, ∀ f ∈ w461946 x, ∃ s ∈ v124024 U, s ≠ 0 ∧ s⁻¹ ∈ w461946 x ∧ s * f ∈ v124024 U) ∧
      ∀ W : ValuationSubring X.functionField, v124024 U ⊆ W → ∃ x ∈ U, w685947 W (w461946 x))

def w624375 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] (e : X.functionField ≃+* K),
  (∀ a, e (v996365 t a) = algebraMap R K a) → ∀ x : X, ∃ (U : X.Opens) (B : Subalgebra R K) (z : K), x ∈ U ∧
    IsAffineOpen U ∧ (B : Set K) = e '' v124024 U ∧ w449565 B z

def w572412 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (e : X.functionField ≃+* K),
  (∀ a, e (v996365 t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K), w731189 𝒜

def w944772 (P : ∀ {F : Type} [Field F] (C : w285463 F) (O : ValuationSubring F) (𝒳 : Scheme.{0})
    (_ : 𝒳 ⟶ Spec (.of O)) (_ : C.X ⟶ 𝒳), Prop) : Prop := ∀ (F : Type) [Field F] (C : w285463 F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t → IsPullback i C.hom t (spec O.subtype) → P C O 𝒳 t i

def w135718 : Prop := w944772 fun {F} _ C O 𝒳 t i => IsOpenImmersion i ∧ ∃ (_ : IsIntegral 𝒳)
  (e : 𝒳.functionField ≃+* C.field), ∀ a : O, e (v996365 t a) = algebraMap F C.field a

def w346717 : Prop := w944772 fun _ _ _ t _ => SmoothOfRelativeDimension 1 t

def w093951 : Prop := ∀ (F : Type) [Field F] (C : w285463 F), v510282 F C.field ∧
  ∃ e : C.X ≃ {W : ValuationSubring C.field // Over F W}, ∀ x, (e x).1.toSubring = w461946 x ∧
    ((e x).1 ≠ ⊤ → IsClosed {x} ∧ x ≠ genericPoint C.X)

def w158171 : Prop := ∀ (F : Type) [Field F] (C : w285463 F) (f : C.field), IsAlgebraic F f →
  ∃ c, algebraMap F C.field c = f

def v801307 : Prop := ∀ (F : Type) [Field F] (C : w285463 F),
  ∃ e : C.v294081 ≃ w683356 F C.field, ∀ x, (e x).1.toSubring = w461946 x.v903378

def w556828 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : w285463 F) (U V : C.X.Opens), C.v372544 U V →
  ∃ A B : Subalgebra F C.field, v665085 A B ∧ C.w918602 U = A.toSubmodule ∧ C.w918602 V = B.toSubmodule ∧
    C.w918602 (U ⊓ V) = (A ⊔ B).toSubmodule

def v651840 : Prop := ∀ (F : Type) [Field F] (C C' : w285463 F) (e : C'.field →ₐ[F] C.field), ∃ f : C.X ⟶ C'.X,
  f ≫ C'.hom = C.hom ∧ C.X.fromSpecStalk (genericPoint C.X) ≫ f =
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ C'.X.fromSpecStalk (genericPoint C'.X)

def v036195 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 →
  (∀ f, f ∈ v911682 R φ ⊔ v911682 R φ⁻¹ ↔ ∃ n : ℕ, φ ^ n * f ∈ v911682 R φ) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_left (a := v911682 R φ) (b := v911682 R φ⁻¹))).toRingHom) ∧
  IsOpenImmersion (spec (Subalgebra.inclusion (le_sup_right (a := v911682 R φ) (b := v911682 R φ⁻¹))).toRingHom)

def w198344 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K), φ ≠ 0 → Nonempty (w993481 R φ)

def w229024 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : w993481 R φ), IsSeparated G.t

def w221399 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : w993481 R φ), φ ≠ 0 →
  ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Module.Finite (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K)) →
    IsProper G.t) ∧ ((∀ ψ ∈ ({φ, φ⁻¹} : Set K), Algebra.Smooth R (v911682 R ψ)) → Smooth G.t)

def w208223 : Prop := ∀ (F K : Type) [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (φ : K)
  (G : w993481 O φ), φ ≠ 0 → ∃ (G' : w993481 F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec O.subtype)

def w928313 : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : w993481 F φ),
  w199692 F K → Transcendental F φ → GeometricallyIntegral G.t

def w677285 : Prop := ∀ (F K : Type) [Field F] [PerfectField F] [Field K] [Algebra F K] (φ : K) (G : w993481 F φ),
  w199692 F K → Transcendental F φ → ∃ (C : w285463 F) (e : C.X ≅ G.X), e.hom ≫ G.t = C.hom ∧
    Nonempty (C.field ≃ₐ[F] K) ∧ ∃ U V, C.v372544 U V

def w411065 : Prop := ∀ (g r : ℕ) (ε B : ℝ), w293251 g r ε B ↔ w951758 g r ε B

def v995985 : Prop := ∀ (F ι : Type) [Field F] [Finite ι] (K : ι → Type) [∀ i, CommRing (K i)] [∀ i, Algebra F (K i)],
  ∃ (n : ℕ) (C : Fin n → w285463 F), n ≤ Nat.card ι ∧ ∀ (C' : w285463 F) (i : ι), Nonempty (C'.field ≃ₐ[F] K i) →
    ∃ j, C'.v896800 (C j)

end w439130.w285463
