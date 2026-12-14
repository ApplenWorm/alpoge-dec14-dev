import P.M83536

noncomputable section
namespace w439130.w285463
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
namespace v861911

section
variable {X T : Scheme.{0}} {L : Type} [Field L]

abbrev v586620 (p : Spec (.of L) ⟶ X) : X := p (IsLocalRing.closedPoint L)

def w868817 (t : Spec (.of L) ⟶ T) {V : T.Opens} (g : Γ(T, V)) (z : L) : Prop :=
  ∃ h : v586620 t ∈ V, Scheme.stalkClosedPointTo t (T.presheaf.germ V _ h g) = z

variable [IsIntegral X]

def w470903 (X : Scheme.{0}) [IsIntegral X] : Spec (.of X.functionField) ⟶ X := X.fromSpecStalk (genericPoint X)

def w818004 (U : X.Opens) (f : X.functionField) : Prop := ∀ z ∈ U, f ∈ w461946 z

def w714790 (π : X ⟶ T) {V : T.Opens} (g : Γ(T, V)) (f : X.functionField) : Prop :=
  ∃ h : genericPoint X ∈ π ⁻¹ᵁ V, X.presheaf.germ _ _ h (π.app V g) = f

def v702672 (p : Spec (.of L) ⟶ X) (b : Set L) (U : X.Opens) (S : Set X.functionField) : Prop :=
  v586620 p ∈ U ∧ ∀ f ∈ S, ∃ z ∈ b, v230335 p f z

end

def w246068 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X], (∀ f : X.functionField, IsOpen {z | f ∈ w461946 z} ∧
  IsOpen {z | w784698 z f} ∧ ∀ z, f ∈ w461946 z → (w784698 z f ↔ ¬ w593040 z f)) ∧
  (∀ y z : X, z ⤳ y → w461946 y ≤ w461946 z) ∧ ∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)), ∀ z ∈ U,
    X.presheaf.germ U _ h a ∈ w461946 z ∧ (w784698 z (X.presheaf.germ U _ h a) ↔ z ∈ X.basicOpen a)

def w189488 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (L : Type) [Field L] (p : Spec (.of L) ⟶ X),
  (∃ φ : w461946 (v586620 p) →+* L, (∀ f z, v230335 p f z ↔ ∃ h, φ ⟨f, h⟩ = z) ∧ ∀ f, φ f ≠ 0 ↔ w784698 (v586620 p) f.1) ∧
  (∀ (U : X.Opens) (h : genericPoint X ∈ U) (a : Γ(X, U)) z, v586620 p ∈ U →
    (v230335 p (X.presheaf.germ U _ h a) z ↔ w868817 p a z)) ∧ ∀ (L' : Type) [Field L'] (σ : L →+* L'),
      v586620 (spec σ ≫ p) = v586620 p ∧ ∀ f z', v230335 (spec σ ≫ p) f z' ↔ ∃ z, v230335 p f z ∧ σ z = z'

def w795906 : Prop := ∀ (T : Scheme.{0}) (V : T.Opens) (L : Type) [Field L], (∀ t : Spec (.of L) ⟶ T,
  (v586620 t ∈ V → ∃ φ : Γ(T, V) →+* L, ∀ g, (∀ z, w868817 t g z ↔ φ g = z) ∧ (φ g ≠ 0 ↔ v586620 t ∈ T.basicOpen g)) ∧
  (∀ (L' : Type) [Field L'] (σ : L →+* L') (g : Γ(T, V)) z, w868817 t g z → w868817 (spec σ ≫ t) g (σ z)) ∧
    ∀ (T' : Scheme.{0}) (π : T ⟶ T') (V' : T'.Opens) (h : V ≤ π ⁻¹ᵁ V') (g : Γ(T', V')) z, v586620 t ∈ V →
      (w868817 t (π.appLE V' V h g) z ↔ w868817 (t ≫ π) g z)) ∧
  (IsAffineOpen V → ∀ φ : Γ(T, V) →+* L, ∃! t : Spec (.of L) ⟶ T, ∀ g, w868817 t g (φ g))

def w793787 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] [CompactSpace X] (𝒰 : Ultrafilter ℕ) (L : ℕ → Type)
  [∀ k, Field (L k)] (Ω : Type) [Field Ω] (ℓ : (∀ k, L k) →+* Ω) (p : ∀ k, Spec (.of (L k)) ⟶ X), v146281 𝒰 ℓ →
    ∃ q : Spec (.of Ω) ⟶ X, (∀ U : X.Opens, v586620 q ∈ U → ∀ᶠ k in 𝒰, v586620 (p k) ∈ U) ∧
      ∀ f z, v230335 q f z → ∃ w, ℓ w = z ∧ ∀ᶠ k in 𝒰, v230335 (p k) f (w k)

def w535222 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (L : Type) [Field L]
  (p : Spec (.of L) ⟶ X) (O : ValuationSubring L), (∀ n : ℕ, (n : L)⁻¹ ∈ O) →
    ∃ y, v586620 p ⤳ y ∧ ∀ f ∈ w461946 y, ∃ z ∈ O, v230335 p f z

def w881974 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (b : X ⟶ Spec (.of ℚ)) [IsProper b] (ι : Type) [Finite ι]
  (U : ι → X.Opens) (S : ι → Set X.functionField), ⨆ i, U i = ⊤ → (∀ i, (S i).Finite ∧ ∀ f ∈ S i, w818004 (U i) f) →
    ∃ N, ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ X) (β : ℕ+ → Set L), w862952 β → ∃ i, v702672 p (β N) (U i) (S i)

def v983624 : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] (π : X ⟶ T) (b : T ⟶ Spec (.of ℚ)) [IsSeparated b]
  (U : X.Opens) (V : T.Opens) (f : X.functionField), IsAffineOpen U → IsAffineOpen V → genericPoint X ∈ U ⊓ π ⁻¹ᵁ V →
  w818004 (U ⊓ π ⁻¹ᵁ V) f → ∃ (n : ℕ) (a g' : Fin n → X.functionField) (g : Fin n → Γ(T, V)),
    (∀ j, w818004 U (a j) ∧ w714790 π (g j) (g' j)) ∧ f = ∑ j, a j * g' j

def w934377 : Prop := ∀ (Φ : w919280) (ι κ : Type) [Finite ι] [Finite κ] (W : ι → Φ.X.Opens) (V : ι → Φ.T.Opens)
  (U : κ → Φ.X.Opens) (S : ι → Set Φ.X.functionField) (S' : ι → κ → Set Φ.X.functionField), ⨆ i, W i = ⊤ → ⨆ j,
    U j = ⊤ →
  (∀ i, W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧ (S i).Finite ∧ ∀ f ∈ S i, w818004 (W i) f) →
  (∀ i j, IsAffineOpen (U j) ∧ (S' i j).Finite ∧ ∀ f ∈ S' i j, w818004 (U j ⊓ Φ.π ⁻¹ᵁ V i) f) →
    ∃ N, ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ Φ.X) (β : ℕ+ → Set E), w862952 β → ∃ i, v702672 p (β N) (W i)
      (S i) ∧
      ∀ (L : Type) [Field L] (σ : E →+* L) (q : Spec (.of L) ⟶ Φ.X) (β' : ℕ+ → Set L), w862952 β' →
        (∀ M, Set.MapsTo σ (β M) (β' M)) → q ≫ Φ.π = spec σ ≫ p ≫ Φ.π → ∃ j, v702672 q (β' N) (U j) (S' i j)

def v476997 : Prop := ∀ (Y X : Scheme.{0}) [IsIntegral Y] [IsIntegral X] (i : Y ⟶ X),
  v586620 (w470903 Y ≫ i) = i (genericPoint Y) ∧ ∀ z : Y, ∀ f ∈ w461946 (i z), ∃ f', v230335 (w470903 Y ≫ i) f f' ∧
    f' ∈ w461946 z ∧ (w784698 z f' ↔ w784698 (i z) f) ∧
      ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ Y) a, v586620 p = z → (v230335 (p ≫ i) f a ↔ v230335 p f' a)

def w229091 : Prop := ∀ (F : Type) [Field F] (C : w285463 F),
    w470903 C.X ≫ C.hom = spec (algebraMap F C.field) ∧
  (∀ a z, algebraMap F C.field a ∈ w461946 z) ∧
    ∀ (x : C.v294081) f a, v230335 x.1 f a ↔ w593040 x.v903378 (f - algebraMap F _ a)

def w390374 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : w285463 F) (U : C.X.Opens)
  (B : Subalgebra F C.field), IsAffineOpen U → (B : Set C.field) = v124024 U → w967832 B

def w170657 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (x : C.v294081) τ,
    w992691 x τ →
  Transcendental F τ ∧ τ ∈ w461946 x.v903378 ∧ ∀ f ∈ w461946 x.v903378, ∃ e ∈ w461946 x.v903378,
    D F _ f = e • D F _ τ

def w477504 : Prop := ∀ (X T : Scheme.{0}) (π : X ⟶ T) [SmoothOfRelativeDimension 1 π]
    [GeometricallyConnected π],
  GeometricallyIntegral π

def w076684 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (C : w285463 F) (C' : w285463 E) (p : C'.X ⟶ C.X) (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F),
  v624124 p → w486150 n z G → ∃ (z' : Fin 2 → C'.field) (G' : MvPolynomial (Fin 2) E),
    w486150 n z' G' ∧ w338772 G' = finrank F E * w338772 G

def w816080 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : w285463 E) (x : C.v294081) T (m N : ℕ) (h : ℝ) τ
  (s : InfinitePlace E → C.field) (α : InfinitePlace E → E) (s' : FinitePlace E → C.field) (α' : FinitePlace E → E)
  (A : InfinitePlace E → ℝ), 0 < m → 0 < N → w043323 x T m h → w992691 x τ → (Set.range α').Finite →
  (∀ v, w884518 x T m τ (s v) (α v) ∧ 1 ≤ A v ∧
    ∀ σ, InfinitePlace.mk σ = v → w588337 σ m (s v) τ ≤ ENNReal.ofReal (A v)) →
  (∀ v, w884518 x T m τ (s' v) (α' v) ∧ w931088 (((N : C.field) * s' v) • v440608 E m (D E _ τ)) v.1) →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) ≤
      h + m * ∑ v : InfinitePlace E, v.mult * Real.log (2 * A v) + finrank ℚ E * Real.log N

def w752698 {E : Type} [Field E] [NumberField E] {C : w285463 E} (x : C.v294081) {n n' : ℕ} (a : Fin n → E)
    (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E) (Y : Set (C.field × E))
  (Z : Finset (C.field × C.field × E)), w992691 x τ ∧ l ≠ 0 ∧ Y.Finite ∧ (∀ y ∈ Y, w884518 x ∅ m τ y.1 y.2) ∧
    Z.card ≤ M ∧ (∀ z ∈ Z, w147810 τ M H z) ∧ ∀ β : ℕ+ → Set E, w862952 β → ∃ y ∈ Y,
      (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧ ∀ β' : ℕ+ → Set C.field, w862952 β' →
        (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) → ∃ z ∈ Z, w077896 (β' N) m y.1 z

def w406963 : Prop := ∀ (m k M : ℕ) (N : ℕ+) (δ : ℝ), 0 < m → 0 < δ → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : w285463 E) (x : C.v294081) (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 → 0 ≤ H →
  w752698 x a b m k M N H → w043323 x ∅ m h → m * (logHeight a - logHeight b) ≤ k * h + δ * H + c * finrank ℚ E

def w487496 {F : Type} [Field F] (C : w285463 F) (t : C.field) (c : C.X →
    C.field) : Prop := Transcendental F t ∧
  ∀ y, c y ≠ 0 ∧ ∀ s : C.field, s • D F _ t ∈ w334086 F (w461946 y : Set C.field) ↔ s / c y ∈ w461946 y

def w849592 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) t c, w487496 C t c →
  0 < C.w236986 → ∀ y, ∃ m > 0, ∃ s, (∀ z, s / c z ^ m ∈ w461946 z) ∧ w784698 y (s / c y ^ m)

def w132239 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F), ∃ t c, w487496 C t c ∧
  D (Base C.hom) C.field t ≠ 0 ∧
    ∀ y, ∃ U e, y ∈ U ∧ w290935 C.hom U (e • D (Base C.hom) C.field t) ∧ ∀ z ∈ U, w784698 z (e / c z)

end v861911

namespace w919280
open v861911
variable (Φ : w919280)

abbrev K : Type := Φ.X.functionField

def v494048 (c f e : Φ.K) : Prop := D (Base Φ.π) Φ.K f = (e * c) • Φ.θ

def v412393 (z : Φ.X) : Prop := ∃ f ∈ w461946 z, ∃ e, Φ.v494048 (Φ.c z) f e ∧ w784698 z e

def w978773 (τ : Φ.T) : Prop := ∀ z, Φ.π z = τ → Φ.v412393 z

structure w558414 where
  U : Φ.X.Opens
  V : Φ.T.Opens
  le : U ≤ Φ.π ⁻¹ᵁ V
  mem : genericPoint Φ.X ∈ U
  affine : IsAffineOpen U
  w250295 : IsAffineOpen V

def w558414.A {Φ : w919280} (P : Φ.w558414) : Type := Γ(Φ.T, P.V)

def w558414.B {Φ : w919280} (P : Φ.w558414) : Type := Γ(Φ.X, P.U)

instance (P : Φ.w558414) : CommRing P.A := inferInstanceAs (CommRing Γ(Φ.T, P.V))
instance (P : Φ.w558414) : CommRing P.B := inferInstanceAs (CommRing Γ(Φ.X, P.U))
instance (P : Φ.w558414) : Algebra P.A P.B := (Φ.π.appLE P.V P.U P.le).hom.toAlgebra

def w558414.ι {Φ : w919280} (P : Φ.w558414) : P.B →+* Φ.K := (Φ.X.presheaf.germ P.U _ P.mem).hom

structure w289150 extends Φ.w558414 where
  e : Φ.K
  δ : Derivation tow558414.A tow558414.B tow558414.B
  w829620 : w251316 δ
  nodal : w300133 δ
  slope : ∀ a, Φ.v494048 e (tow558414.ι a) (tow558414.ι (δ a))
  unit : ∀ z ∈ U, w784698 z (e / Φ.c z)

theorem w196662 (y : Φ.X) : ∃ χ : Φ.w289150, y ∈ χ.U := by
  obtain ⟨U, e, mem, ⟨V, h, g, a, a', δ, d, n, s⟩, u⟩ := Φ.w667821 y
  exact ⟨⟨⟨U, V, h, g, a, a'⟩, e, δ, d, n, fun a => (s a).trans (mul_smul _ _ _).symm, u⟩, mem⟩

structure w689945 extends Φ.w289150 where
  n : ℕ
  u : Fin n → tow558414.B
  γ : Fin n → Fin n → tow558414.B
  g : Set tow558414.A
  h : tow558414.A → Fin n → tow558414.B
  finite : g.Finite
  eq : ∀ l, u l = ∑ l', γ l l' * δ (u l')
  eq' : ∀ a ∈ g, algebraMap _ _ a = ∑ l, h a l * δ (u l)
  smooth : ∀ τ ∈ V, Φ.w978773 τ ↔ ∃ a ∈ g, τ ∈ Φ.T.basicOpen (U := V) a

def w689945.w918602 {Φ : w919280} (P : Φ.w689945) : Set Φ.K :=
  P.ι '' (Set.range P.u ∪ Set.range (Function.uncurry P.γ) ∪ Set.image2 P.h P.g Set.univ)

structure w233111 (E : Type) [Field E] : Type 1 where
  C : w285463 E
  t : Spec (.of E) ⟶ Φ.T
  i : C.X ⟶ Φ.X
  isPullback : IsPullback i C.hom Φ.π t

variable {Φ} {E : Type} [Field E] (φ : Φ.w233111 E)

abbrev w233111.q : Spec (.of φ.C.field) ⟶ Φ.X := w470903 φ.C.X ≫ φ.i

def w233111.v533563 (P : Φ.w558414) (t : P.A →+* E) (ρ : P.B →+* φ.C.field) : Prop :=
  v586620 φ.q ∈ P.U ∧ (∀ g, w868817 φ.t (V := P.V) g (t g)) ∧ ∀ a, v230335 φ.q (P.ι a) (ρ a)

def w233111.w232148 (ϑ : Ω[φ.C.field⁄E]) : Prop := ϑ ≠ 0 ∧ ∀ f e f' e', Φ.v494048 (Φ.c (v586620 φ.q)) f e → v230335 φ.q f f' →
  v230335 φ.q e e' → D E φ.C.field f' = e' • ϑ

end w919280

namespace v861911
open w919280

def w175935 : Prop := ∀ (Φ : w919280) (y : Φ.X), Φ.c y ≠ 0 ∧ (∀ᶠ z in nhds y, w784698 z (Φ.c y / Φ.c z)) ∧
  (∀ z, z ⤳ y → w784698 z (Φ.c y / Φ.c z)) ∧ ∀ f ∈ w461946 y, ∃ e ∈ w461946 y, Φ.v494048 (Φ.c y) f e

def w518864 : Prop := ∀ Φ : w919280, IsOpen {z | Φ.v412393 z} ∧ IsOpen {τ | Φ.w978773 τ} ∧
  ∀ χ : Φ.w289150, ∀ z ∈ χ.U, Φ.v412393 z ↔ ∃ a, z ∈ Φ.X.basicOpen (U := χ.U) (χ.δ a)

def v420879 : Prop := ∀ Φ : w919280, ∃ (n : ℕ) (P : Fin n → Φ.w689945), ⨆ j, (P j).U = ⊤

def w451858 (P : ∀ {Φ : w919280} {E : Type} [Field E] [CharZero E], Φ.w233111 E → Prop) : Prop :=
  ∀ (Φ : w919280) (E : Type) [Field E] [CharZero E] (φ : Φ.w233111 E), P φ

def w013625 : Prop := w451858 fun {Φ E} _ _ φ => ∀ P : Φ.w558414, (v586620 φ.q ∈ P.U → ∃ t ρ, φ.v533563 P t ρ) ∧
  ∀ t ρ, φ.v533563 P t ρ → v129616 t ρ ∧ IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = v124024 (φ.i ⁻¹ᵁ P.U) ∧ ∀ (R : Type) [CommRing R] [Algebra E R]
      (ν : P.B →+* R), ν.comp (algebraMap _ _) = (algebraMap E R).comp t →
        ∃ μ : Algebra.adjoin E (Set.range ρ) →ₐ[E] R, ∀ a, μ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ = ν a

def w059014 : Prop := w451858 fun {Φ _} _ _ φ => (∀ z, Φ.v412393 (φ.i z)) ∧ Φ.w978773 (v586620 φ.t)

def w022963 : Prop := w451858 fun φ => ∃ ϑ, φ.w232148 ϑ

def w615009 : Prop := w451858 fun {Φ E} _ _ φ => ∀ ϑ, φ.w232148 ϑ → ∀ z : φ.C.X, ∃ κ ≠ 0,
  v230335 φ.q (Φ.c (φ.i z) / Φ.c (v586620 φ.q)) κ ∧ (∀ f ∈ w461946 z, ∃ e ∈ w461946 z, D E φ.C.field f = (e * κ) • ϑ) ∧
    ∃ f ∈ w461946 z, ∃ e, w784698 z e ∧ D E φ.C.field f = (e * κ) • ϑ

def w274879 : Prop := ∀ (Φ : w919280) (E : Type) [Field E] [NumberField E] (φ : Φ.w233111 E) (x : φ.C.v294081),
  ∃ (τ κ : φ.C.field) (l : E), w992691 x τ ∧ l ≠ 0 ∧ φ.w232148 (κ • D E _ τ) ∧ ∀ T (m : ℕ) (η : Φ.K) η' α,
    (∀ z ∉ T, η / Φ.c (φ.i z) ^ m ∈ w461946 (φ.i z)) → v230335 φ.q (η / Φ.c (v586620 φ.q) ^ m) η' →
    v230335 (x.1 ≫ φ.i) (η / Φ.c (v586620 (x.1 ≫ φ.i)) ^ m) α → α ≠ 0 → w884518 x T m τ (η' * κ ^ m) (α * l ^ m)

def w194389 : Prop := ∀ (Φ : w919280) (V : Φ.T.Opens), (∀ τ ∈ V, Φ.w978773 τ) →
  SmoothOfRelativeDimension 1 (Φ.π ∣_ V)

def w287232 : Prop := ∀ (Φ : w919280) (E : Type) [Field E] (t : Spec (.of E) ⟶ Φ.T), Φ.w978773 (v586620 t) →
  ∃ φ : Φ.w233111 E, φ.t = t

def w053051 : Prop := w451858 fun {Φ E} _ _ φ => ∀ (P : Φ.w558414) (L : Type) [Field L] [Algebra E L]
  (t : P.A →+* E) (ρ : P.B →+* L), (∀ g, w868817 φ.t (V := P.V) g (t g)) → v129616 t ρ →
    Algebra.Transcendental E L → Nonempty (φ.C.field ≃ₐ[E] L)

def w934375 : Prop := ∀ (Φ : w919280) (P : Φ.w558414) (g : P.A), w606679 Φ.π →
  (∀ τ ∈ Φ.T.basicOpen (U := P.V) g, Φ.w978773 τ) → w833705 P.B g

def w538774 {X : Scheme.{0}} [IsIntegral X] (c : X → X.functionField) : Prop :=
  ∀ y, ∀ᶠ z in nhds y, w784698 z (c y / c z)

def w758139 (P : ∀ {X : Scheme.{0}} [IsIntegral X] {n n' : ℕ}, (X → X.functionField) →
    (Fin n → X.functionField) → (Fin n' → X.functionField) → ℕ → Prop) : Prop := ∀ (X : Scheme.{0}) [IsIntegral X]
  (n n' : ℕ) c (s : Fin n → X.functionField) (r : Fin n' → X.functionField) (k : ℕ), w538774 c →
    v381033 c s r k → P c s r k

def w730643 : Prop := ∀ (X T : Scheme.{0}) [IsIntegral X] [CompactSpace X] (π : X ⟶ T) (c : X → X.functionField)
  (O : X → X.Opens), w538774 c → w507382 π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (W : Fin ν → X.Opens)
    (V : Fin ν → T.Opens) (η : Fin ν → X.functionField), ⨆ i, W i = ⊤ ∧ ∀ i, (∃ y, W i ≤ O y) ∧ W i ≤ π ⁻¹ᵁ V i ∧
      IsAffineOpen (V i) ∧ (∀ z, π z ∈ V i → η i / c z ^ m ∈ w461946 z) ∧ ∀ z ∈ W i, w784698 z (η i / c z ^ m)

def w871134 : Prop := w758139 fun {X} _ _ _ c s r k => ∀ y, ∃ (O : X.Opens) (j : _), y ∈ O ∧ r j ≠ 0 ∧
  ∀ z ∈ O, ∀ (m : ℕ) η i, w784698 z (η / c z ^ m) → s i ^ m / (r j ^ m * η ^ k) ∈ w461946 z

def w921031 : Prop := w758139 fun {X} _ _ _ c s r k => ∀ (E : Type) [Field E] (p : Spec (.of E) ⟶ X) a b
  (m : ℕ), v720516 p s a → v720516 p r b → ∃ l ≠ 0, ∀ η G α G' i j, s i ^ m = G * r j ^ m * η ^ k → v230335 p G G' →
    v230335 p (η / c (v586620 p) ^ m) α → l * a i ^ m = G' * b j ^ m * α ^ k

def w895486 : Prop := ∀ (Φ : w919280) (P : Φ.w689945) (n m : ℕ) (N : ℕ+), w606679 Φ.π → ∃ (M c : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.w233111 E) (τ κ : φ.C.field) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E), φ.w232148 (κ • D E _ τ) → w486150 n z G → ∃ Z : Finset (φ.C.field × φ.C.field × E),
      Z.card ≤ M ∧ (∀ z ∈ Z, w147810 τ M (c * (w338772 G + finrank ℚ E)) z) ∧ ∀ (β : ℕ+ → Set φ.C.field)
        (η : Φ.K) η',
        w862952 β → v702672 φ.q (β N) P.U (insert (η / P.e ^ m) P.w918602) →
          v230335 φ.q (η / Φ.c (v586620 φ.q) ^ m) η' → ∃ z ∈ Z, w077896 (β (N * N')) m (η' * κ ^ m) z

def w899850 : Prop := ∀ (Φ : w919280) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n : ℕ),
  w507382 Φ.π Φ.c → w606679 Φ.π → v381033 Φ.c s r k → ∃ m > 0, ∃ (M c : ℕ) (N : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.w233111 E) (x : φ.C.v294081) (z : Fin 2 → φ.C.field)
    (G : MvPolynomial (Fin 2) E) a b, w486150 n z G → v720516 (x.1 ≫ φ.i) s a → v720516 (x.1 ≫ φ.i) r b →
      w752698 x a b m k M N (c * (w338772 G + finrank ℚ E))

end v861911
end w439130.w285463
