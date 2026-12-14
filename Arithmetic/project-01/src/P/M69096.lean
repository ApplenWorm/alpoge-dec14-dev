module
public import P.M72878
public import P.M22139

@[expose] public section

noncomputable section
namespace w439130.v875870
open AlgebraicGeometry NumberField Module IsLocalRing w439130.V.w052580 w667230

def w761390 {S R ι : Type} [CommRing S] [CommRing R] [Algebra S R] (δ : ι → Derivation S R R) (L : List ι) (h : R) :
    R := L.foldr (fun i x => δ i x) h

def v511422 {S R : Type} [CommRing S] [CommRing R] [Algebra S R] {n : ℕ} (δ : Fin n → Derivation S R R) (u : Fin n → R) :
    R := (Matrix.of fun i j => δ j (u i)).det

def w685947 {K : Type} [Field K] (O : ValuationSubring K) {A : Type} [CommRing A] [IsLocalRing A] (ρ : A →+* K) :
    Prop := (∀ a, ρ a ∈ O) ∧ ∀ a ∈ maximalIdeal A, O.valuation (ρ a) < 1

def w032380 {K ι : Type} [Field K] (O : ValuationSubring K) (t : ι → K) : Prop :=
  (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def w210087 : Prop := ∀ (R Γ : Type) [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) (r : ℕ)
  (δ : Fin r → Derivation ℤ R R) (z : Fin r → R) (h : R), (∀ a, v a ≤ 1) → (∀ i, v (z i) ≠ 0 ∧ v (z i) < 1) →
  IsUnit (v511422 δ z) → Associated h (∏ i, z i) → ∃ L : Fin r → List (Fin r), (∀ m, (L m).length < r) ∧
    v (v511422 δ fun m => w761390 δ (L m) h) ≠ 0 ∧
      ∏ m, v (w761390 δ (L m) h) ≤ v h * v (v511422 δ fun m => w761390 δ (L m) h)

def w471806 : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [Algebra.FormallySmooth A R]
  (d : Derivation ℤ A A), ∃ δ : Derivation ℤ R R, ∀ a, δ (algebraMap A R a) = algebraMap A R (d a)

def w640785 : Prop := ∀ (R : Type) [CommRing R] (I : Ideal R) (d : Derivation ℤ R R),
  ∃ δ : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R), ∀ a, δ (algebraMap R _ a) = algebraMap R _ (d a)

def w631700 : Prop := ∀ (A R K : Type) [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] [Algebra A R]
  [Module.Flat A R] [IsLocalHom (algebraMap A R)] [Field K] (ρ : A →+* K) (O : ValuationSubring K), w685947 O ρ →
    ∃ (L : Type) (_ : Field L) (O' : ValuationSubring L) (ι : K →+* L) (ρ' : R →+* L),
      ρ'.comp (algebraMap A R) = ι.comp ρ ∧ w685947 O' ρ' ∧ O'.comap ι = O

def w562526 : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (n r : ℕ) (δ : Fin n → Derivation ℤ R R)
  (p : Fin n → R) (z : Fin r → R), Ideal.span (Set.range p) = maximalIdeal R → IsUnit (v511422 δ p) →
    w184522 z → ∃ l : Fin r ↪ Fin n, IsUnit (v511422 (δ ∘ l) z)

def v893284 : Prop := ∀ (A K : Type) [CommRing A] [IsLocalRing A] [Field K] (ρ : A →+* K) (O : ValuationSubring K)
  (n : ℕ) (d : Fin n → Derivation ℤ A A) (y p : Fin n → A) (h : A), w685947 O ρ →
  (∀ i l, d l (y i) = if i = l then 1 else 0) → Ideal.span (Set.range p) = maximalIdeal A → IsUnit (v511422 d p) →
  ρ h ≠ 0 → w204718 h → ∃ u : Fin n → A,
    (∀ i, (∃ l, u i = y l) ∨ ∃ L : List (Fin n), L.length < n ∧ u i = w761390 d L h) ∧ ρ (v511422 d u) ≠ 0 ∧
      ∏ i, O.valuation (ρ (u i)) ≤ O.valuation (ρ h) * O.valuation (ρ (v511422 d u))

def w144540 : Prop := w210087 → w471806 → w640785 → w631700 → w562526 →
  v893284

def w478902 : Prop := ∀ (k : Type) [Field k] (V : w667230 k) (O : ValuationSubring V.K),
  (∀ c : k, algebraMap k V.K c ∈ O) → ∃ x : V.X, ∀ f, w078076 x f → f ∈ O

def w138085 : Prop := ∀ (k : Type) [Field k] (V : w667230 k) (U : V.X.affineOpens) (x : V.X) (f : V.K),
  x ∈ U.1 → w078076 x f → ∃ a b : V.K, (∀ y ∈ U.1, w078076 y a ∧ w078076 y b) ∧ w784698 x b ∧ b * f = a

def w686008 : Prop := ∀ (k : Type) [Field k] (V : w667230 k) (U : V.X.affineOpens), (∃ x, x ∈ U.1) →
  ∃ (s : ℕ) (t : Fin s → V.K), w462873 U t

def w558865 : Prop := ∀ (k : Type) [Field k] (V : w667230 k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, w078076 x f) → f ∈ O) → ∃ x ∈ U.1, IsClosed ({x} : Set V.X) ∧
    ∃ O' ≤ O, w685947 O' (algebraMap (V.X.presheaf.stalk x) V.K)

def w914881 : Prop := ∀ (k : Type) [Field k] (V : w667230 k) (U : V.X.affineOpens) (s : ℕ) (t : Fin s → V.K)
  (x : V.X), w462873 U t → x ∈ U.1 → ∃ I : Fin V.dim → Fin s,
    LinearIndependent V.K (fun l => KaehlerDifferential.D k V.K (t (I l))) ∧ ∀ f, w078076 x f →
      ∃ c : Fin V.dim → V.K, (∀ l, w078076 x (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (t (I l))

def w851153 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (x : V.X),
  IsClosed ({x} : Set V.X) → ∃ p : Fin V.dim → V.X.presheaf.stalk x, Ideal.span (Set.range p) = maximalIdeal _ ∧
    ∀ f, w078076 x f → ∃ c : Fin V.dim → V.K, (∀ l, w078076 x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (algebraMap _ V.K (p l))

def w893318 : Prop := ∀ (k : Type) [Field k] (V : w667230 k), Module.rank V.K Ω[V.K⁄k] = V.dim

def w921072 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K D : V.v211053) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ h : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → w462873 U t → K.w943873 ω → K.w660656 U κ → D.w417471 →
  D.w660656 U h → w032380 O t → ∃ (I : Fin V.dim → Fin s) (d : Fin V.dim → Derivation k V.K V.K)
    (u : Fin V.dim → V.K), (∀ i l, d l (t (I i)) = if i = l then 1 else 0) ∧ (∃ c ∈ O, κ⁻¹ • ω = c • v633096 (t ∘ I)) ∧
      (∀ i, (∃ l, u i = t l) ∨ ∃ L : List (Fin V.dim), L.length < V.dim ∧ u i = w761390 d L h) ∧
        1 ≤ O.valuation (h * v511422 d u / ∏ i, u i)

def w127531 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K : V.v211053) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → w462873 U t → K.w943873 ω → K.w660656 U κ → w032380 O t →
    ∃ I : Fin V.dim → Fin s, ∃ c ∈ O, κ⁻¹ • ω = c • v633096 (t ∘ I)

def w380311 : Prop := v893284 → w558865 → w914881 → w851153 → w893318 →
  w486553 → w921072

def w286158 : Prop := w558865 → w914881 → w486553 → w127531

def w103097 : Prop := w138085 → w914881

end w439130.v875870
