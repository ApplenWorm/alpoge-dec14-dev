import P.M64048

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter Height KaehlerDifferential
open w285463 w285463.v861911 w285463.v296206

theorem w519636 : w997902 := v296206.w519636 v861911.w652370 w285463.w049560

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n₁ n₂ n₃ n₄ : ℕ}

abbrev v542217 (U : ValuationSubring L) : Prop := ∀ q : ℚ, (q : L) ∈ U

def Le (b : Set L) (k k' : ℕ) (l : L) (A : Fin n₁ → L) (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) : Prop :=
  ∃ j i', ∀ i j', ∃ G ∈ b, l * (A i ^ k' * B' j' ^ k) = G * (B j ^ k' * A' i' ^ k)

def w300071 (U : ValuationSubring L) (k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) (γ : L) : Prop := γ ≠ 0 ∧ ∃ i j,
  (∀ i', U.valuation (A i') ≤ U.valuation (A i)) ∧ (∀ j', U.valuation (B j') ≤ U.valuation (B j)) ∧
    U.valuation (A i) = U.valuation γ ^ k * U.valuation (B j)

def w781595 (O : ValuationSubring L) (A : Fin n₁ → L) (a : Fin n₁ → K) : Prop :=
  a ≠ 0 ∧ ∃ μ, ∀ i, O.valuation (μ * A i - algebraMap K L (a i)) < 1

def w623087 {X : Scheme.{0}} [IsIntegral X] (q : Spec (.of L) ⟶ X) (U : ValuationSubring L) (y : X) : Prop :=
  v586620 q ⤳ y ∧ ∀ f ∈ w461946 y, ∃ z ∈ U, v230335 q f z

structure v886155 (Φ : w903946) (d : Derivation K L L) : Type where
  q : Spec (.of L) ⟶ Φ.X
  p : Spec (.of K) ⟶ Φ.X
  A : Fin Φ.ν → L
  B : Fin Φ.ν' → L
  base : q ≫ Φ.π = spec (algebraMap K L) ≫ p ≫ Φ.π
  smooth : Φ.v412393 (v586620 q)
  off : v586620 q ∉ Set.range Φ.z
  w369831 : A ≠ 0
  w253090 : B ≠ 0
  cross : ∀ (u f g : Φ.K) f' a b i j, D (Base Φ.π) Φ.K f = g • Φ.θ → v230335 q f f' → v230335 q (u * Φ.s i) a →
    v230335 q (u * g ^ Φ.k * Φ.r j) b → A i * b = d f' ^ Φ.k * a * B j

variable {Φ Φ' : w903946} {d : Derivation K L L} (S : v886155 Φ d)

abbrev v886155.v074912 (U : ValuationSubring L) (γ : L) : Prop := w300071 U Φ.k S.A S.B γ

abbrev v886155.Le (S' : v886155 Φ' d) (b : Set L) : Prop := w478512.Le b Φ.k Φ'.k 1 S.A S.B S'.A S'.B

def v886155.w029298 (γ : Φ.X → L) : Prop := ∀ y, v586620 S.q ⤳ y → γ y ≠ 0 ∧
  (∀ z, v586620 S.q ⤳ z → v230335 S.q (Φ.v222264 y / Φ.v222264 z) (γ y / γ z)) ∧ (∀ f e f' e', Φ.v494048 (Φ.v222264 y) f e →
    v230335 S.q f f' → v230335 S.q e e' → d f' ^ Φ.k = (e' * γ y) ^ Φ.k) ∧ ∃ T : Finset Φ.K, (∀ f ∈ T, f ∈ w461946 y) ∧
      ∀ U, (∀ f ∈ T, ∃ z ∈ U, v230335 S.q f z) → S.v074912 U (γ y)

def w103443 (Φ : w903946) (p : Spec (.of K) ⟶ Φ.X) (w : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (σ : E →+* K) (a : Fin Φ.ν → E) (b : Fin Φ.ν' → E), v720516 p Φ.s (σ ∘ a) ∧ v720516 p Φ.r (σ ∘ b) ∧
    w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

end

def w045605 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : w903946} {d : Derivation K L L},
    v886155 Φ d → Prop) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (Φ : w903946)
  (d : Derivation K L L) (S : v886155 Φ d), P S

def w144963 (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → Prop) : Prop :=
  ∀ (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type) [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K Ω : Type)
    [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω), v146281 𝒰 e →
    v146281 𝒰 ℓ → (∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k)) → P 𝒰 e ℓ

def w841495 : Prop := ∀ (L : Type) [Field L] (U : ValuationSubring L) (n₁ n₂ k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) γ,
  0 < k → B ≠ 0 → w300071 U k A B γ → (∀ γ', w300071 U k A B γ' → U.valuation γ = U.valuation γ') ∧
    ∀ (n₃ n₄ k' : ℕ) (A' : Fin n₃ → L) (B' : Fin n₄ → L) γ', 0 < k' → B' ≠ 0 → w300071 U k' A' B' γ' →
      (Le U k k' 1 A B A' B' ↔ U.valuation γ ≤ U.valuation γ')

def w075803 : Prop := ∀ (k k' : ℕ) (N : ℕ+), 0 < k → 0 < k' → ∃ c : ℝ, ∀ (K E E' : Type) [Field K] [CharZero K]
  [Algebra.IsAlgebraic ℚ K] [Field E] [NumberField E] [Field E'] [NumberField E'] (σ : E →+* K) (σ' : E' →+* K)
  (n₁ n₂ n₃ n₄ : ℕ) (a : Fin n₁ → E) (b : Fin n₂ → E) (a' : Fin n₃ → E') (b' : Fin n₄ → E') (l : K), a ≠ 0 → b ≠ 0 →
  a' ≠ 0 → b' ≠ 0 → l ≠ 0 → (∀ β, w862952 β → Le (β N) k k' l (σ ∘ a) (σ ∘ b) (σ' ∘ a') (σ' ∘ b')) →
    (logHeight a - logHeight b) / (k * finrank ℚ E) ≤ (logHeight a' - logHeight b') / (k' * finrank ℚ E') + c

def w832689 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n₁ n₂ n₃ n₄ k k' : ℕ) (N : ℕ+) (A : Fin n₁ → L)
  (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) (a b a' b' : _ → K), ∀ O ∈ w683356 K L, w781595 O A a →
  w781595 O B b → w781595 O A' a' → w781595 O B' b' → Le O k k' 1 A B A' B' → Le O k' k 1 A' B' A B →
  (∀ β, w862952 β → Le (β N) k k' 1 A B A' B') → ∃ l ≠ 0, ∀ β, w862952 β → Le (β N) k k' l a b a' b'

def w012734 : Prop := w253974 fun {K} L _ _ _ W => ∀ (U : ValuationSubring L) (s : Finset L) (F : L), w652623 W U →
  (∀ x ∈ s, x ∈ U) → (∃ x ∈ s, Transcendental K x) → (∀ O, Over K O → (∀ x ∈ s, x ∈ O) → F ∈ O) →
  (∀ V : v005280 L W, (∀ x ∈ s, x ∈ V.V) → ∀ x ∈ s, w492574 K V.V x → F ∈ V.V) → F ∈ U

def w615998 : Prop := w045605 fun {K L} _ _ _ {Φ _} S => ∀ W : ValuationSubring K, v542217 W → ∃ τ : Φ.T,
  ∀ U : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ U) → ∃ y, w623087 S.q U y ∧ Φ.π y ⤳ τ ∧ (w652623 W U → Φ.π y = τ)

def v893965 : Prop := w045605 fun S => ∃ γ, S.w029298 γ

def w399436 : Prop := w045605 fun {K L} _ _ _ {_ _} S => ∀ (W : ValuationSubring K) (U : ValuationSubring L), v542217 W →
  w652623 W U → ∃ j > 0, ∃ η γ, S.v074912 U γ ∧ U.valuation η = U.valuation γ ^ j ∧ ∀ U' : ValuationSubring L,
    (∀ a ∈ W, algebraMap K L a ∈ U') → ∃ γ', S.v074912 U' γ' ∧ U'.valuation η ≤ U'.valuation γ' ^ j

def v795747 : Prop := w045605 fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, v542217 U →
  ∃ γ v, S.v074912 U γ ∧ U.valuation γ ≤ U.valuation (d v / v)

def w795810 : Prop := w045605 fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, v542217 U → ∃ (s : Finset L) (γ : L),
  (∀ x ∈ s, x ∈ U) ∧ (∃ x ∈ s, d x ≠ 0) ∧ ∀ U' : ValuationSubring L, v542217 U' → (∀ x ∈ s, x ∈ U') →
    S.v074912 U' γ ∧ ∀ x ∈ s, U'.valuation (d x) ≤ U'.valuation γ

def w576900 : Prop := w373576 fun K L _ _ _ => ∀ (Φ Φ' : w903946) (d : Derivation K L L) (S : v886155 Φ d) (S' : v886155 Φ' d),
  (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ U : ValuationSubring L, v542217 U → S.Le S' U

def w904764 : Prop := ∀ (𝒰 : Ultrafilter ℕ) (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K), v146281 𝒰 e → (∀ k, IsAlgClosed (E k)) → IsAlgClosed K

def w816200 : Prop := w144963 fun _ {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ d : ∀ k, Derivation (E k) (L k) (L k),
  ∃ δ : Derivation K Ω Ω, ∀ w, δ (ℓ w) = ℓ fun k => d k (w k)

def w466863 : Prop := w144963 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ (Φ : w903946)
  (d : ∀ k, Derivation (E k) (L k) (L k)) (δ : Derivation K Ω Ω) (S : ∀ k, v886155 Φ (d k)),
  (∀ w, δ (ℓ w) = ℓ fun k => d k (w k)) → ∃ S' : v886155 Φ δ, w464321 𝒰 ℓ (fun k => (S k).q) S'.q ∧
    (∀ i, S'.A i = ℓ fun k => (S k).A i) ∧ ∀ j, S'.B j = ℓ fun k => (S k).B j

def v622112 : Prop := ∀ (Φ : w903946) (y : Φ.X), Φ.v412393 y → ∃ (O : Φ.X.Opens) (u : Φ.K) (N : ℕ), y ∈ O ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (d : Derivation K L L) (S : v886155 Φ d), v586620 S.q ∈ O →
    ∃ x, v230335 S.q u x ∧ d x ≠ 0 ∧ (adjoin K (v157218 S.q) = ⊤ → FiniteDimensional K⟮x⟯ L ∧ finrank K⟮x⟯ L ≤ N) ∧
      ∃ s : Finset L, v157218 S.q ⊆ adjoin K (s : Set L) ∧ ∀ z ∈ s, IsAlgebraic K⟮x⟯ z

def v301065 : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (δ : Derivation K Ω Ω) (x : Ω),
  δ x ≠ 0 → Transcendental K x ∧ ∀ s : Finset Ω, (∀ z ∈ s, IsAlgebraic K⟮x⟯ z) → ∃ (L : IntermediateField K Ω)
    (d : Derivation K L L), w563048.V.w523590 K L ∧ (s : Set Ω) ⊆ L ∧ ∀ z : L, δ z = δ x * d z

def v633830 : Prop := w045605 fun {K Ω} _ _ _ {Φ δ} S => ∀ (L : IntermediateField K Ω) (d : Derivation K L L) (μ : Ω),
  v157218 S.q ⊆ L → (∀ z : L, δ z = μ * d z) → ∃ (S' : v886155 Φ d) (ν : Ω), ν ≠ 0 ∧
    (∀ i, S.A i = μ ^ Φ.k * ν * S'.A i) ∧ ∀ j, S.B j = ν * S'.B j

def w263206 : Prop := w144963 fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => (∀ k, IsAlgClosed (E k)) → IsAlgClosed K →
  ∀ M : IntermediateField K Ω, w563048.V.w523590 K M → ∀ O : ValuationSubring M, Over K O → ∃ P : ∀ k, ValuationSubring (L k),
    (∀ k, Over (E k) (P k)) ∧ ∀ (z : M) w, z = ℓ w → (∀ᶠ k in 𝒰, w k ∈ P k) → z ∈ O

def v992012 : Prop := ∀ Φ Φ' : w903946, ∃ N : ℕ+, ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L]
  [Algebra K L] (d : Derivation K L L) (S : v886155 Φ d) (S' : v886155 Φ' d), adjoin K (v157218 S.q) = ⊤ →
  adjoin K (v157218 S'.q) = ⊤ → (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ β, w862952 β → S.Le S' (β N)

def v232118 : Prop := ∀ (Φ : w903946) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ) (C : w285463 K) (p : C.X ⟶ P.C.X) (x : C.v294081),
  Φ.w749004 Φ.s Φ.r Φ.k m P w → v624124 p → p x.v903378 = P.x.v903378 → ∃ (t : _) (i : C.X ⟶ Φ.X),
    IsPullback i C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = p ⁻¹' P.Δ ∧ w103443 Φ (x.1 ≫ i) w

def w913029 : Prop := ∀ (Φ : w903946) (K : Type) [Field K] [CharZero K] (φ : Φ.w233111 K) (x : φ.C.v294081)
  (d : Derivation K φ.C.field φ.C.field), d ≠ 0 → φ.i x.v903378 ∉ Set.range Φ.z → ∃ S : v886155 Φ d, S.q = φ.q ∧
    ∀ (z : φ.C.X) (O : ValuationSubring φ.C.field), O.toSubring = w461946 z → ∃ κ, ∃ a ∈ O, S.v074912 O (κ / a) ∧
      (∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) ∧ (∃ f ∈ O, O.valuation (d f) = O.valuation κ) ∧
      (O.valuation a < 1 → O.valuation (d a) = O.valuation κ) ∧ (O.valuation a < 1 ↔ φ.i z ∈ Set.range Φ.z)

def v669850 : Prop := ∀ (Φ : w903946) (K : Type) [Field K] [CharZero K] (φ : Φ.w233111 K) (x : φ.C.v294081)
  (d : Derivation K φ.C.field φ.C.field) (S : v886155 Φ d) (O : ValuationSubring φ.C.field) a b, S.q = φ.q →
  O.toSubring = w461946 x.v903378 → v720516 (x.1 ≫ φ.i) Φ.s a → v720516 (x.1 ≫ φ.i) Φ.r b →
    w781595 O S.A a ∧ w781595 O S.B b

def v879065 : Prop := w285463.v497744

structure w674407 : Prop extends w788348

structure w440375 : Prop extends w674407 where
  w500210 : w478512.w841495

structure w974520 : Prop extends w440375 where
  w893869 : w478512.w075803

structure w927318 : Prop extends w974520 where
  w835674 : w478512.w832689

structure w302020 : Prop extends w927318 where
  w505963 : w478512.w012734

structure w029876 : Prop extends w302020 where
  w633247 : w478512.w615998

structure w095361 : Prop extends w029876 where
  w762991 : w478512.v893965

structure w014425 : Prop extends w095361 where
  w620734 : w478512.w399436

structure w492299 : Prop extends w014425 where
  w529453 : w478512.v795747

structure w185475 : Prop extends w492299 where
  w267447 : w478512.w795810

structure w164000 : Prop extends w185475 where
  w712367 : w478512.w576900

structure w271118 : Prop extends w164000 where
  w487079 : w478512.w904764

structure w465156 : Prop extends w271118 where
  w275877 : w478512.w816200

structure w233325 : Prop extends w465156 where
  w295013 : w478512.w466863

structure w210300 : Prop extends w233325 where
  w481151 : w478512.v622112

structure w230568 : Prop extends w210300 where
  w015128 : w478512.v301065

structure w680426 : Prop extends w230568 where
  w715340 : w478512.v633830

structure w221166 : Prop extends w680426 where
  w809420 : w478512.w263206

structure w369971 : Prop extends w221166 where
  w206998 : w478512.v992012

structure w601563 : Prop extends w369971 where
  w690660 : w478512.v232118

structure w034607 : Prop extends w601563 where
  w915741 : w478512.w913029

structure w424773 : Prop extends w034607 where
  w600129 : w478512.v669850

end w439130.v240138.w478512
