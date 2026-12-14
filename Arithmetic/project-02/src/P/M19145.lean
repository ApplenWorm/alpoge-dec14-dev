import P.M65371
import P.M43151

noncomputable section
namespace w439130.w285463
open w705092 CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial IsLocalRing
open w439130.w705092.Field (w096939 w699490)
open scoped LaurentSeries

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def w763001 (B : Subalgebra R K) (T : Set (ValuationSubring K)) : Prop := ∃ J : Ideal B,
  (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) ∧ Module.Finite R (B ⧸ J) ∧ Algebra.FormallyUnramified R (B ⧸ J)

def w733139 (𝒜 : Set (Subalgebra R K × K)) (T : Set (ValuationSubring K)) : Prop := ∀ c ∈ 𝒜, ∃ J : Ideal c.1,
  (∀ f ∈ J, ∀ P ∈ T, (c.1 : Set K) ⊆ P → P.valuation f.1 < 1) ∧ Algebra.FormallyUnramified R (c.1 ⧸ J)

variable (R) in
def w618691 [IsLocalRing R] (W : ValuationSubring K) : Prop :=
  Over R W ∧ ∀ a ∈ maximalIdeal R, W.valuation (algebraMap R K a) < 1

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def w628572 (g : ℕ) (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (φ : V) : Prop := ∃ (κ L : Type) (_ : Field κ)
  (_ : Field L) (_ : Algebra κ L) (ρ : V →+* L), (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ w782387 κ L g ∧
    ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def v264124 (g : ℕ) (w : AbsoluteValue k ℝ) (j : K →ₐ[k] k⸨X⸩) {V : ValuationSubring K} (φ : V) : Prop :=
  w628572 g w φ ∧ w096939 j φ.1 ∧ (j φ.1).order < 0

def w989255 (g : ℕ) (w : AbsoluteValue k ℝ) (O : ValuationSubring k) (j : K →ₐ[k] k⸨X⸩)
    (T : Set (ValuationSubring K)) : Prop := ∃ (V : ValuationSubring K) (φ : V), v264124 g w j φ ∧ w763001 (v911682 O φ.1) T

end

def v101491 {X : Scheme.{0}} [IsIntegral X] (T : Set X) : Set (ValuationSubring X.functionField) :=
  {W | ∃ y ∈ T, W.toSubring = w461946 y}

def w450933 (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ℕ) (_ : FinitePlace F)
    (_ : ValuationSubring F) (_ : K →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (g : ℕ) (w : FinitePlace F) (O : ValuationSubring F) (j : K →ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) →
    w782387 F K g → (∃ t, (j t).order = 1) → P g w O j

structure w937633 {M : v827334} (Γ : w233111 M) (P₀ : ValuationSubring M.K) (T : Set (ValuationSubring M.K))
    (B : Subalgebra M.O M.K) : Prop where
  finite : T.Finite
  off : P₀ ∉ T
  place : ∀ P ∈ insert P₀ T, Over M.F P ∧ P ≠ ⊤
  w050328 : w733139 M.w961102 (insert P₀ T)
  mem : ∀ f, f ∈ B ↔ f ∈ Γ.V ∧ ∀ P ≠ P₀, Over M.F P → f ∈ P
  w630204 : w967832 (Algebra.adjoin M.F (B : Set M.K))
  fibre : ∃ B' : Subalgebra M.v760515 Γ.L, (B' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ B} ∧ w967832 B'

def w912831 : Prop := w699490 fun {k K} _ _ _ _ j => ∀ (y : K) (n : ℕ), w096939 j y → (j y).order = -(n : ℤ) →
  0 < n → Transcendental k y ∧ finrank k⟮y⟯ K = n ∧ ∀ f, f ∈ v911682 k y ↔ w096939 j f

def w478951 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ u : K, Transcendental k u → k⟮u⟯ = ⊤ → w782387 k K 0 ∧ v911682 k u = Algebra.adjoin k {u}) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, w782387 k K 0 → (∃ t, (j t).order = 1) → (∃ u : K, k⟮u⟯ = ⊤ ∧ (j u).order < 0) ∧
      ∀ u : K, k⟮u⟯ = ⊤ → (j u).order < 0 → w096939 j u ∧ (j u).order = -1

def w788159 : Prop := w450933 fun {F K} _ _ _ _ g w _ j => ∀ (V : ValuationSubring K) (φ : V), w628572 g w.1 φ →
  ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), w541206.w575226 μ Φ ∧
    (∀ f, w096939 j f → (f ∈ V ↔ ∀ n, w ((Φ (j f)).coeff n) ≤ 1)) ∧ ∀ n : ℕ, 2 * g ≤ n → ∃ f : V, w096939 j f.1 ∧
      (Φ (j f.1)).order = -(n : ℤ) ∧ (Φ (j f.1)).leadingCoeff = 1 ∧ (0 < n → v264124 g w.1 j f)

def w817490 : Prop := w450933 fun {_ K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V), w628572 g w.1 φ →
  ∀ ψ ∈ ({φ.1, φ.1⁻¹} : Set K), Algebra.Smooth O (v911682 O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

def w044564 : Prop := w450933 fun {F K} _ _ _ _ g w O j => ∀ (V : ValuationSubring K) (φ : V), v264124 g w.1 j φ →
  (∀ f, f ∈ v911682 O φ.1 ↔ w096939 j f ∧ f ∈ V) ∧ Algebra.adjoin F (v911682 O φ.1 : Set K) = v911682 F φ.1 ∧
    (∀ f ∈ v911682 F φ.1, ∃ a : O, a ≠ 0 ∧ a • f ∈ v911682 O φ.1) ∧
      ∃ s : v911682 O φ.1⁻¹ →ₐ[O] O, ∀ b, 0 ≤ (j b.1).order ∧ (s b : F) = (j b.1).coeff 0

def w879514 : Prop := w450933 fun {F K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V) (κ L : Type)
  [Field κ] [Field L] [Algebra κ L] (ρ : V →+* L), w628572 g w.1 φ → Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range →
    Transcendental κ (ρ φ) ∧ ρ '' {f | f.1 ∈ v911682 O φ.1} = v911682 κ (ρ φ)

def w429489 : Prop := ∀ (M : v827334) (Γ : w233111 M) (W : ValuationSubring M.K), w618691 M.O W →
  ∃ Q A, w214054 Γ Q A ∧ w685947 W (A : Set M.K)

def w445861 : Prop := ∀ (M : v827334) (Γ : w233111 M) Q A (T : Set (ValuationSubring M.K)), w214054 Γ Q A →
  w733139 M.w961102 T → (∀ P ∈ T, Over M.F P ∧ P ≠ ⊤) → ∀ P ∈ T, (A : Set M.K) ⊆ P →
    (∀ P' ∈ T, (A : Set M.K) ⊆ P' → P' = P) ∧ ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) < 1 →
      ∃ c ∈ maximalIdeal M.O, ∃ a ∈ A, P.valuation (f.1 - c • a) < 1

def w375439 : Prop := ∀ (M : v827334) (Γ : w233111 M) P₀ T B, w937633 Γ P₀ T B → ∀ P ∈ T, ∀ W ≤ P, w618691 M.O W →
  (∀ y, W.valuation y < 1 → ∃ c ∈ maximalIdeal M.O, ∃ y' ∈ W, y = c • y') ∧ ∀ Q A, w214054 Γ Q A →
    w685947 W (A : Set M.K) → B ≤ A ∧ ∀ y, y ∈ W ↔ ∃ a ∈ A, P.valuation (y - a) < 1

def w729471 : Prop := ∀ (M : v827334) (Γ : w233111 M) P₀ T B, w937633 Γ P₀ T B → ∀ y,
  (∀ P ∈ T, ∀ W ≤ P, w618691 M.O W → y ∈ W) → ∃ b ∈ B, ∀ P ∈ T, ∀ W ≤ P, w618691 M.O W → W.valuation (y - b) < 1

def w258087 : Prop := w641546 fun O F _ _ _ _ => PerfectField F → PerfectField (ResidueField O) → ∀ (E : Type)
  [CommRing E] [IsReduced E] [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E]
  (C : Subalgebra O E) (π : O), Irreducible π → C ≤ integralClosure O E →
  (∀ e ∈ integralClosure O E, ∃ c ∈ C, ∃ e' ∈ integralClosure O E, e = c + π • e') →
  (∀ e ∈ integralClosure O E, ∀ e' ∈ integralClosure O E, e ^ 2 = π • e' → ∃ e'' ∈ integralClosure O E, e = π • e'') →
    Module.Finite O C ∧ Algebra.FormallyUnramified O C

def w820159 : Prop := ∀ (M : v827334) (Γ : w233111 M) P₀ T B, w937633 Γ P₀ T B → w763001 B T

def w394424 : Prop := w450933 fun {F K} _ _ _ _ g w O j => ∀ (𝒜 : Set (Subalgebra O K × K))
  (P₀ : ValuationSubring K) (T : Set (ValuationSubring K)), w731189 𝒜 → (∀ f, 0 ≤ (j f).order ↔ f ∈ P₀) → T.Finite →
  P₀ ∉ T → (∀ P ∈ T, Over F P ∧ P ≠ ⊤) → w733139 𝒜 (insert P₀ T) → w989255 g w.1 O j T

def w167499 : Prop := w450933 fun {_ K} _ _ _ _ g w O j => ∀ (T : Set (ValuationSubring K))
  (I : Ideal (w801563 j)), (∀ f (a : w801563 j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    w989255 g w.1 O j T → w486990 g I w.1

def w055124 : Prop := w450933 fun {F K} _ _ _ _ g w O j => 0 < g → ∀ (ι : w801563 j →ₐ[F] F⸨X⸩) (μ : F)
  (B : Subalgebra O.toSubring (w801563 j)), w374000 g w.1 ι μ → (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) →
  Submodule.span F (B : Set (w801563 j)) = ⊤ → Algebra.Smooth O.toSubring B → ∃ (V : ValuationSubring K) (φ : V),
    v264124 g w.1 j φ ∧ ∀ f (a : w801563 j), j f = a.1 → (a ∈ B ↔ f ∈ V)

def w128850 : Prop := w450933 fun {_ K} _ _ _ _ g w O j => 0 < g → ∀ (T : Set (ValuationSubring K))
  (I : Ideal (w801563 j)), (∀ f (a : w801563 j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    w486990 g I w.1 → w989255 g w.1 O j T

def w203944 : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : O[X]), g.Monic →
  (Algebra.FormallyUnramified O (AdjoinRoot g) ↔ IsUnit g.discr)

def w271509 : Prop := w450933 fun {F K} _ _ _ _ g w O j => g = 0 → (∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 →
  ∃ (V : ValuationSubring K) (φ : V), φ.1 = y ∧ v264124 g w.1 j φ ∧ v911682 O y = Algebra.adjoin O {y}) ∧
    ∀ (V : ValuationSubring K) (φ : V), v264124 g w.1 j φ →
      ∃ y : K, F⟮y⟯ = ⊤ ∧ (j y).order < 0 ∧ v911682 O φ.1 = Algebra.adjoin O {y}

def w015788 : Prop := w450933 fun {F K} _ _ _ _ g w O j => g = 0 → ∀ (T : Set (ValuationSubring K)) (u : K)
  (f : F[X]), F⟮u⟯ = ⊤ → (j u).order < 0 → f.Monic → (∀ p : F[X], f ∣ p ↔ ∀ P ∈ T, P.valuation (aeval u p) < 1) →
    (w989255 g w.1 O j T ↔ w966096 f w)

def w712523 : Prop := ∀ (F : Type) [Field F] (C : w285463 F) (y : C.X) (W : ValuationSubring C.field),
  W.toSubring = w461946 y → (∀ f, w593040 y f ↔ W.valuation f < 1) ∧ (IsClosed {y} ↔ W ≠ ⊤) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra F Ω] (ρ : W →+* Ω), Function.Surjective ρ →
      (∀ (a : F) (f : W), f.1 = algebraMap F _ a → ρ f = algebraMap F Ω a) → C.hom.residueDegree y = finrank F Ω

def w645623 : Prop := w944772 fun {F} _ C O 𝒳 t i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  (∀ a : O, e (v996365 t a) = algebraMap F C.field a) ∧ ∀ y, e '' w461946 (i y) = w461946 y

def w686463 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X Z : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (z : Z ⟶ X) [IsClosedImmersion z] [Etale (z ≫ t)]
  (e : X.functionField ≃+* K), (∀ a, e (v996365 t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K),
    w731189 𝒜 ∧ w733139 𝒜 {P | ∃ y ∈ Set.range z, (P : Set K) = e '' w461946 y}

def w772365 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : w285463 F) (O : ValuationSubring F)
  (φ : C.field) (G : w993481 O φ), Transcendental F φ → ∃ i : C.X ⟶ G.X, IsPullback i C.hom G.t (spec O.subtype) ∧
    C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (v911682 O φ).val.toRingHom ≫ G.a

def w762229 : Prop := ∀ (F : Type) [Field F] (C : w285463 F) (O : ValuationSubring F) (φ : C.field)
  (G : w993481 O φ) (i : C.X ⟶ G.X), i ≫ G.t = C.hom ≫ spec O.subtype →
  C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (v911682 O φ).val.toRingHom ≫ G.a →
  ∀ (y : C.X) (W : ValuationSubring C.field), W.toSubring = w461946 y →
    (∀ p : PrimeSpectrum (v911682 O φ), i y = G.a p ↔ φ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1) ∧
      ∀ p : PrimeSpectrum (v911682 O φ⁻¹), i y = G.b p ↔ φ⁻¹ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1

def w355591 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : w993481 R φ)
  (J : Ideal (v911682 R φ)) (s : v911682 R φ⁻¹ →ₐ[R] R), φ ≠ 0 → Module.Finite R (v911682 R φ ⧸ J) →
  Algebra.Etale R (v911682 R φ ⧸ J) → (∀ b, b.1 = φ⁻¹ → s b = 0) → ∃ (Z : Scheme.{0}) (z : Z ⟶ G.X),
    IsClosedImmersion z ∧ Etale (z ≫ G.t) ∧ ∀ y, y ∈ Set.range z ↔
      (∃ p : PrimeSpectrum (v911682 R φ), J ≤ p.asIdeal ∧ y = G.a p) ∨
        ∃ p : PrimeSpectrum (v911682 R φ⁻¹), RingHom.ker s ≤ p.asIdeal ∧ y = G.b p

def w073755 (Q : ∀ {F : Type} [Field F] [NumberField F] (P : Pair F) (_ : FinitePlace F) (_ : ValuationSubring F)
    (_ : P.C.field →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F) j, (∀ a, a ∈ O ↔ w a ≤ 1) → w877088 P.x j → Q P w O j

def w576155 : Prop := w073755 fun P w O j => P.w127933 O → w989255 P.C.w236986 w.1 O j (v101491 (P.Δ : Set P.C.X))

def w577854 : Prop := w073755 fun P w O j => w989255 P.C.w236986 w.1 O j (v101491 (P.Δ : Set P.C.X)) → P.w127933 O

end w439130.w285463
