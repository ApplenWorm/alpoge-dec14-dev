import P.M89478
import P.M19765

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

set_option linter.unusedVariables false

structure w123865 : Prop where
  w395860 : w731238
  centre : w285463.w615998
  sections : v768034
  w237414 : w135718
  w964028 : w346717
  w345368 : w093951
  w038380 : w472705
  w144733 : w374779
  w110899 : w899582
  powers : w177257
  w290114 : w203065
  w346957 : w281528
  standard : w508443
  w558289 : w654132
  w012388 : w505700
  w974589 : w400494
  rank : v861911.v589840
  cramer : v861911.w199437
  w715147 : v861911.w683542
  w182433 : v861911.w633263

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def w652623 (W : ValuationSubring K) : Prop := ∀ a : F, algebraMap F K a ∈ W ↔ a ∈ O

structure w039318 (B : Subalgebra O K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType O B
  w348245 : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)
  w050415 : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, w285463.Over F W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : O, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, w285463.Over F W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def w929671 (h : Fin n → K) : Prop :=
  ∀ W, w652623 O W → (∀ b ∈ B (ch W), d b / θ (ch W) ∈ W.nonunits) → h (ch W) ∈ W.nonunits

structure w731189 (ν : ℕ) : Prop where
  patch : ∀ i, w039318 O d (B i) (θ i)
  cover : ∀ W, w652623 O W → (B (ch W) : Set K) ⊆ W
  count : ∀ h : Fin (ν + 1) → Fin n → K, (∀ k i, h k i ∈ B i) →
    ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ w929671 O d B θ ch (∑ k, a k • h k)

def w799124 (w : ℕ) (φ : K) : Prop :=
  ∀ W : ValuationSubring K, w285463.Over F W → ∃ z ∈ W, ∃ c ∈ W, φ = c * d z ^ w

def v359387 (w : ℕ) {N : ℕ} (G : Fin N → K) : Prop := LinearIndependent F G ∧
  (∀ φ, w799124 d w φ ↔ φ ∈ Submodule.span F (.range G)) ∧
    ∀ a : Fin N → F, (∀ j, a j ∈ O) ↔ ∀ i, (∑ j, a j • G j) / θ i ^ w ∈ B i

end

def w699490 (p : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ValuationSubring F),
    Derivation F K K → Prop) : Prop := w403514 fun F K _ _ _ _ => ∀ (O : ValuationSubring F) (d : Derivation F K K),
  O ≠ ⊤ → d ≠ 0 → p O d

def w771678 (p : ∀ {F K₀ K : Type} [Field F] [NumberField F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F w687479]
    [Algebra K₀ K] [Algebra w687479 K] (_ : Frame w687479 K), Derivation F K₀ K₀ → Prop) : Prop :=
  w403514 fun F K₀ _ _ _ _ => ∀ (K : Type) [Field K] [Algebra F w687479] [Algebra K₀ K] [Algebra w687479 K] [Algebra F K]
    [IsScalarTower F K₀ K] [IsScalarTower F w687479 K] [w030724 w687479 K] (X : Frame w687479 K) (d : Derivation F K₀ K₀),
    adjoin w687479 (Set.range (algebraMap K₀ K)) = ⊤ → X.x ∈ Set.range (algebraMap K₀ K) →
    (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a)) → p X d

def v342224 : Prop := ∀ (F : Type) [Field F] [NumberField F] (O : ValuationSubring F), O ≠ ⊤ →
  IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O)

def w150497 : Prop := ∀ (A B K : Type) [CommRing A] [CommRing B] [Field K] [Algebra A B] (δ : Derivation A B B)
  (φ : B →+* K), Algebra.FiniteType A B → w300133 δ → (∃ b, φ (δ b) ≠ 0) → Function.Injective φ →
    ∀ W : ValuationSubring K, (∀ b, φ b ∈ W) → ∃ u, φ u ≠ 0 ∧ φ (δ u) ≠ 0 ∧ φ u / φ (δ u) ∈ W

def w240853 : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (δ : Derivation A B B),
  w251316 δ → δ ≠ 0 → ∀ (p : Ideal B) [p.IsPrime], Algebra.FormallySmooth A (Localization.AtPrime p) → ∃ b, δ b ∉ p

def v384581 : Prop := ∀ (κ Y : Type) [Field κ] [PerfectField κ] (k : Y → Type) [∀ y, Field (k y)]
  [∀ y, Algebra κ (k y)] (ν : ℕ), (∀ (Ω : Type) [Field Ω] [Algebra κ Ω], ENat.card (Σ y, k y →ₐ[κ] Ω) ≤ ν) →
    ∀ h : Fin (ν + 1) → ∀ y, k y, ¬LinearIndependent κ h

def v269328 : Prop := w699490 fun {F K} _ _ _ _ O d => ∀ B θ, w039318 O d B θ →
  (∃ W : ValuationSubring K, w652623 O W ∧ (B : Set K) ⊆ W) →
  ∀ (N : ℕ) (h : Fin N → K), LinearIndependent F h → ∃ c : F, c ≠ 0 ∧ ∀ a : Fin N → F, ∑ j, a j • h j ∈ B →
    ∀ j, c * a j ∈ O

def v973028 : Prop := w699490 fun {F K} _ _ _ _ O d => ∀ (n ν : ℕ) (B : Fin n → _) θ ch, w731189 O d B θ ch ν →
  ∀ (w N : ℕ) (e : Fin N → K), LinearIndependent F e → (∀ φ, w799124 d w φ ↔ φ ∈ Submodule.span F (.range e)) →
    ∃ G : Fin N → K, v359387 O d B θ w G

def v976633 : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (N ν : ℕ) (Λ : Submodule O (Fin N → O)),
  (∀ h : Fin (ν + 1) → Fin N → O, ∃ a : Fin (ν + 1) → O, (∃ k, IsUnit (a k)) ∧ ∑ k, a k • h k ∈ Λ) →
    ∃ γ : Matrix (Fin N) (Fin N) O, IsUnit γ.det ∧ ∀ j : Fin N, ν ≤ j → γ j ∈ Λ

def v442897 : Prop := ∀ (K : Type) [Field K] (B : Subring K) (π : B) (p : Ideal B), IsNoetherianRing B →
  IsFractionRing B K → π ≠ 0 → (Ideal.span {π}).IsRadical → p ∈ (Ideal.span {π}).minimalPrimes →
    ∃ W : ValuationSubring K, (∀ f, f ∈ W ↔ ∃ a s : B, s ∉ p ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ W.nonunits ↔ a ∈ p) ∧
      (∀ f : K, f ≠ 0 → ∃ k : ℤ, W.valuation (f / (π : K) ^ k) = 1) ∧ IsCoatom W

def v556251 : Prop := w699490 fun {_ K} _ _ _ _ O d => ∀ B θ, w039318 O d B θ → ∃ T : Finset (ValuationSubring K),
  ∀ W ∉ T, w652623 O W → (B : Set K) ⊆ W → ∀ b ∈ B, ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits

def w233111 : Prop := ∀ (F : Type) [Field F] (C : w285463 F) (O : ValuationSubring F) [IsDiscreteValuationRing O]
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (v996365 t a) = algebraMap F C.field a) ∧ (∀ x f, e f ∈ w461946 x ↔ f ∈ w461946 (i x)) ∧
      ∀ y, (∀ a : O, (v996365 t a)⁻¹ ∈ w461946 y) → y ∈ Set.range i

def w828840 : Prop := ∀ (F : Type) [Field F] (C : w285463 F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [LocallyOfFiniteType t]
  (i : C.X ⟶ 𝒳) (e : 𝒳.functionField ≃+* C.field) (U : 𝒳.Opens), GeometricallyReduced t →
  (∀ a : O, e (v996365 t a) = algebraMap F C.field a) → (∀ x f, e f ∈ w461946 x ↔ f ∈ w461946 (i x)) →
  (∀ y, (∀ a : O, (v996365 t a)⁻¹ ∈ w461946 y) → y ∈ Set.range i) → IsAffineOpen U → genericPoint 𝒳 ∈ U →
    ∃ B : Subalgebra O C.field, (B : Set C.field) = e '' v124024 U ∧ Algebra.FiniteType O B ∧
      IsFractionRing B C.field ∧ (∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) ∧
      (∀ h, (∀ W : ValuationSubring C.field, w285463.Over F W → (B : Set C.field) ⊆ W → h ∈ W) →
        ∃ c : O, c ≠ 0 ∧ c • h ∈ B) ∧ ∀ W : ValuationSubring C.field, w285463.Over F W → (B : Set C.field) ⊆ W →
          ∀ z ∈ W, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ W ∧ s * z ∈ B

def w689945 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (v996365 t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, w290935 t U θ → ∃ B θ', w039318 O d B θ' ∧ (B : Set C.field) = e '' v124024 U ∧
        ∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ v124024 U, w784698 y (e.symm (d (e b) / θ'))

def w874488 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (O : ValuationSubring F) (ν : ℕ)
  (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → w459834 C O ν →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), w731189 O d B θ ch ν

def w149693 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (O : ValuationSubring F), O ≠ ⊤ →
  C.v718286 O → w459834 C O 0

def w539757 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (t : C.field), Transcendental F t →
  ∃ d : Derivation F C.field C.field, d t = 1 ∧ (∀ u, D F _ u = d u • D F _ t) ∧
    (∀ (m : ℕ) φ, φ • v440608 F m (D F _ t) ∈ C.w112251 ∅ m ↔ w799124 d m φ) ∧ (∀ φ, φ • D F _ t ∈ C.w382262 ↔ w799124 d 1 φ) ∧
    ∀ (m : ℕ) φ v, w931088 (φ • v440608 F m (D F _ t)) v → ∀ W : ValuationSubring C.field,
      (∀ a, algebraMap F _ a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def v227629 : Prop := w771678 fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => (∃ ρ : (w687479 ≃ₐ[F] w687479) →* (K ≃+* K),
    (∀ γ c, ρ γ (algebraMap w687479 K c) = algebraMap w687479 K (γ c)) ∧ ∀ γ a, ρ γ (algebraMap K₀ K a) = algebraMap K₀ K a) ∧
  (∀ φ : K, (∀ j : K ≃+* K, (∀ a, j (algebraMap K₀ K a) = algebraMap K₀ K a) → j φ = φ) →
    φ ∈ Set.range (algebraMap K₀ K)) ∧
  ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → LinearIndependent w687479 (algebraMap K₀ K ∘ e)

def w897666 : Prop := w771678 fun {_ K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (w : ℕ) φ,
  w799124 d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0

def w799452 : Prop := w771678 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ w : ℕ,
  X.R w 0 = Submodule.span w687479 (algebraMap K₀ K '' {φ | w799124 d w φ}) ∧ finrank w687479 (X.R 1 0) = w236986 w687479 K ∧
    (2 ≤ w → 2 ≤ w236986 w687479 K → ∃ e : Fin (dim (w236986 w687479 K) w) → K₀, LinearIndependent F e ∧
      ∀ φ, w799124 d w φ ↔ φ ∈ Submodule.span F (.range e))

def w345507 : Prop := ∀ (K : Type) [Field K] [Algebra w687479 K] (K' : Subfield K) (W : ValuationSubring K')
  (v : AbsoluteValue w687479 ℝ), adjoin w687479 (K' : Set K) = ⊤ → IsNonarchimedean v →
  (∀ a h, (⟨algebraMap w687479 K a, h⟩ : K') ∈ W ↔ v a ≤ 1) → ∃ V, w070328 V v ∧ ∀ f : K', (f : K) ∈ V ↔ f ∈ W

def w749953 : Prop := w771678 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F) (n : ℕ) (B : Fin n → _) θ,
  O ≠ ⊤ → (∀ i, w039318 O d (B i) (θ i)) → ∀ (w N : ℕ) (G : Fin N → K₀), v359387 O d B θ w G →
  ∀ v : AbsoluteValue w687479 ℝ, (∀ a : F, v (up a) ≤ 1 ↔ a ∈ O) → ∀ (a : Fin N → w687479) (U : Finset K), (∀ j, v (a j) ≤ 1) →
    (∃ j, v (a j) = 1) → ∃ V, w070328 V v ∧ ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • algebraMap K₀ K (G j) ∈ V

def w617297 : Prop := w771678 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : w209440 F K n') (l : FinitePlace F)
  (O : ValuationSubring F) (n ν : ℕ) (B : Fin n → _) θ ch, 2 ≤ w236986 w687479 K → (∀ a, a ∈ O ↔ l a ≤ 1) →
  (∀ y, C.v542217 F y ↔ y ∈ Set.range (algebraMap K₀ K)) → w731189 O d B θ ch ν → w163250 C X (w236986 w687479 K) l ν

def w976136 : Prop := w771678 fun {F K₀ K} _ _ _ _ _ _ _ _ X _ => ∀ (σ : w687479 →+* ℂ) (m i : ℕ) (φ t : K₀)
  (q p : Polynomial w687479), 2 ≤ m → 0 < i → algebraMap K₀ K t = X.x → Polynomial.aeval (AdjoinSimple.gen w687479 X.x) p =
    Algebra.trace w687479⟮X.x⟯ K ((algebraMap K₀ K φ * Polynomial.aeval X.x q ^ m) ^ i) →
    ∫⁻ T : ℂ, ENNReal.ofReal (‖p.eval₂ σ T‖ ^ (2 / (m * i) : ℝ) / ‖q.eval₂ σ T‖ ^ 2) ≤
      w588337 (σ.comp (algebraMap F w687479)) m φ t

def w098163 : Prop := w771678 fun {E K₁ K} _ _ _ _ _ _ _ _ X _ => ∀ (F : Type) [Field F] [Algebra F w687479] (n : ℕ)
  (C : w209440 F K n) (σ : w687479 →+* ℂ) (m : ℕ) (φ t : K₁), 2 ≤ m → algebraMap K₁ K t = X.x →
  (∀ y, C.v542217 F y → y ∈ Set.range (algebraMap K₁ K)) → w588337 (σ.comp (algebraMap E w687479)) m φ t ≤ 1 →
    w837924 C X σ m (algebraMap K₁ K φ)

def w782076 : Prop := w771678 fun {F K₀ K} _ _ _ _ _ _ _ _ _ _ => ∀ (n : ℕ) (z : Fin 2 → K₀)
  (G : MvPolynomial (Fin 2) F), w486150 n z G →
  ∃ C : w209440 F K n, finrank ℚ F * C.H ≤ w338772 G ∧ 0 ≤ C.H ∧ (∀ y, C.v542217 F y ↔ y ∈ Set.range (algebraMap K₀ K)) ∧
    ∀ (E : Type) [Field E] [Algebra E w687479], ∀ y ∈ Subfield.closure
      (Set.range (algebraMap K₀ K) ∪ Set.range fun a : E => algebraMap w687479 K (up a)), C.v542217 E y

def w424800 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : w285463 E) (m : ℕ) (t t' : C.field), 0 < m →
  Transcendental E t → Transcendental E t' → ∃ c : C.field, c ≠ 0 ∧ ∀ s,
    s • v440608 E m (D E _ t) = (s * c) • v440608 E m (D E _ t') ∧ ∀ σ, C.v296260 σ m s t = w588337 σ m (s * c) t'

def v298554 : Prop := ∀ (F E K₀ K₁ : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field K₀] [Field K₁]
  [Algebra F E] [Algebra F K₀] [Algebra E K₁] (i : K₀ →+* K₁) (t : K₀) (d₀ : Derivation F K₀ K₀)
  (d₁ : Derivation E K₁ K₁), w199692 F K₀ → w199692 E K₁ →
  (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) → adjoin E (Set.range i) = ⊤ → d₀ t = 1 →
  d₁ (i t) = 1 → ∃ (K : Type) (_ : Field K) (_ : Algebra F w687479) (_ : Algebra E w687479) (_ : Algebra w687479 K)
    (_ : Algebra K₀ K) (_ : Algebra K₁ K) (_ : Algebra F K) (_ : Algebra E K) (_ : IsScalarTower F K₀ K)
    (_ : IsScalarTower F w687479 K) (_ : IsScalarTower E K₁ K) (_ : IsScalarTower E w687479 K) (_ : w030724 w687479 K)
    (X : Frame w687479 K), (∀ a : F, up (algebraMap F E a) = up a) ∧ (∀ a, algebraMap K₁ K (i a) = algebraMap K₀ K a) ∧
      adjoin w687479 (Set.range (algebraMap K₀ K)) = ⊤ ∧ X.x = algebraMap K₀ K t ∧
      (∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d₀ a)) ∧ ∀ a, X.D (algebraMap K₁ K a) = algebraMap K₁ K (d₁ a)

def w281183 : Prop := v342224
def w958696 : Prop := w123865 → w150497
def w735172 : Prop := w123865 → w240853
def w348800 : Prop := v384581
def w831906 : Prop := w123865 → v342224 → v269328
def w214733 : Prop := v342224 → v269328 → v973028
def w415281 : Prop := v976633
def w865942 : Prop := v442897
def w878502 : Prop := v342224 → v442897 → v556251
def w287384 : Prop := w233111
def w161242 : Prop := w123865 → w828840
def w087120 : Prop := w123865 → v342224 → w150497 → w240853 → w233111 → w828840 → w689945
def w801586 : Prop := w123865 → v342224 → v384581 → w689945 → w874488
def w410679 : Prop := w123865 → v342224 → w149693
def w069995 : Prop := w123865 → w539757
def w882050 : Prop := w123865 → v227629
def w983494 : Prop := w325526 → w123865 → w897666
def w916949 : Prop := w325526 → v227629 → w897666 → w799452
def w044869 : Prop := w345507
def w765835 : Prop := v342224 → v442897 → v227629 → w345507 → w749953
def w198882 : Prop := v342224 → v973028 → v976633 → v556251 → w799452 → w749953 → w617297
def w907277 : Prop := w123865 → w976136
def w698691 : Prop := w325526 → w123865 → w976136 → w098163
def w969870 : Prop := v227629 → w782076
def w535047 : Prop := w123865 → w424800
def w216668 : Prop := w325526 → w123865 → v298554
def w838271 : Prop := w123865 → w874488 → w149693 → w539757 → v227629 → w799452 → w617297 → w098163 → w782076 →
  w424800 → v298554 → (∀ g, 2 ≤ g → w544339 g) → w887588 → w714041

end w439130.w893729.Scheme
