import P.M45712
import P.M82706
import P.M25736
import P.M26794

noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory w285463
open Scheme (w799124)
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure w032377 : Prop extends Scheme.w123865 where
  w482450 : w902588.w325526
  w842758 : w125935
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

theorem w032377.v451400 (k : w032377) : w566097 := { k, k.tow123865 with }

section
variable {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K)

structure w014824 {A : Type} [CommRing A] [Algebra A K] (B : Subalgebra A K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType A B
  w348245 : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra A k], _root_.IsReduced (k ⊗[A] B)
  w050415 : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, w285463.Over E W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : A, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, w285463.Over E W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W
  gen : ∀ W : ValuationSubring K, w285463.Over E W → (B : Set K) ⊆ W → ∃ z ∈ B, d z ≠ 0 ∧ θ / d z ∈ W

def v795747 (O : ValuationSubring E) (m : ℕ) (φ : K) : Prop :=
  ∀ W, Scheme.w652623 O W → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def v922057 (m : ℕ) : Set K := {φ | w799124 d m φ ∧ ∀ O ≠ ⊤, v795747 d O m φ}

def v359387 (m : ℕ) {n : ℕ} (s : Fin n → K) : Prop :=
  LinearIndependent E s ∧ ∀ φ, w799124 d m φ ↔ φ ∈ Submodule.span E (.range s)

variable [NumberField E]

def w731189 {n : ℕ} (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K) : Prop := (∀ i, w014824 d (B i) (θ i)) ∧
  ∀ W : ValuationSubring K, w285463.Over (𝓞 E) W → ∃ i, (B i : Set K) ⊆ W

def w786310 : Prop := ∃ (n : ℕ) (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K), w731189 d B θ

def w748890 (t : K) (m : ℕ) (h : ℝ) : Prop := ∀ (n : ℕ) (s : Fin n → K) (γ : InfinitePlace E → Matrix (Fin n) (Fin n) E)
  (γ' : FinitePlace E → Matrix (Fin n) (Fin n) E), v359387 d m s →
  (∀ v, (γ v).det ≠ 0 ∧ ∀ i σ, InfinitePlace.mk σ = v → w588337 σ m (∑ j, γ v i j • s j) t ≤ 1) →
  (∀ v, (γ' v).det ≠ 0 ∧ ∀ i, v795747 d (v142819 v) m (∑ j, γ' v i j • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤ h

end

def w924379 {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (m : ℕ) {n : ℕ}
    (s : Fin n → K) (t : K) : ℝ :=
  Real.log (index M s) - ∑ σ : E →+* ℂ, Real.log (w181440 m (w903915 σ m s t)).toReal

def w558414 : Prop := w357613 fun {E A} _ _ _ _ C _ _ f i => ∀ d : Derivation E C.field C.field, d ≠ 0 → ∀ U δ h,
  w449565 f U δ → ∃ (B : Subalgebra A C.field) (θ : C.field), (B : Set C.field) = .range (v243971 C i U h) ∧
    w014824 d B θ ∧ ∀ a, d (v243971 C i U h a) = v243971 C i U h (δ a) * θ

def w966146 : Prop := w944772 fun {E} _ _ C _ f i m => ∀ (d : Derivation E C.field C.field) t,
  Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) →
    w786310 d ∧ ∀ φ, φ • v440608 E m (D E _ t) ∈ v019152 C f i m ↔ φ ∈ v922057 d m

def w085613 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : w285463 E), 2 ≤ C.w236986 →
  finrank E (C.w112251 ∅ 1) = C.w236986 ∧ ∀ m ≥ 2, finrank E (C.w112251 ∅ m) = (2 * m - 1) * (C.w236986 - 1)

def w377011 : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : w285463 E) (d : Derivation E C.field C.field) t
  (m : ℕ) (h : ℝ), Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) → 0 < m → (w433260 C m h ↔ w748890 d t m h)

def v946474 : Prop := w114477 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => ∀ (B : Subalgebra (𝓞 E) K) θ, w014824 d B θ →
  ∀ O : ValuationSubring L, O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' B),
    v795747 d' O m (φ * algebraMap K K' θ ^ m) → φ ∈ Submodule.span O (algebraMap K K' '' B)

def v768034 : Prop := w968477 fun {E K} _ _ _ _ d _ m => ∀ φ,
  (∀ (n : ℕ) (B : Fin n → _) θ, w731189 d B θ → (∀ i, φ / θ i ^ m ∈ B i) → φ ∈ v922057 d m) ∧
    ∀ (B : Subalgebra (𝓞 E) K) θ, w014824 d B θ → φ ∈ v922057 d m → φ / θ ^ m ∈ B

def w809516 : Prop := w968477 fun {E K} _ _ _ _ d _ m => ∃ (n : ℕ) (s : Fin n → K), v359387 d m s

def v973028 : Prop := w968477 fun {E K} _ _ _ _ d _ m => w786310 d → ∃ M : Submodule (𝓞 E) K,
  (M : Set K) = v922057 d m ∧ M.FG ∧ ∀ φ, w799124 d m φ ↔ φ ∈ Submodule.span E (M : Set K)

def w535183 : Prop := w114477 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => w786310 d → ∀ O : ValuationSubring L,
  O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' v922057 d m),
    v795747 d' O m φ ↔ φ ∈ Submodule.span O (algebraMap K K' '' v922057 d m)

def v100803 : Prop := w968477 fun {E K} _ _ _ _ d t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, w903915 σ m s t (fun j => σ (c j)) = w588337 σ m (∑ j, c j • s j) t) ∧
  (∀ c, w903915 (ComplexEmbedding.conjugate σ) m s t (star c) = w903915 σ m s t c) ∧
    (v359387 d m s → w862952 m (w903915 σ m s t))

def w938593 : Prop := w114477 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m =>
  (w199692 L K' ∧ Transcendental L (algebraMap K K' t)) ∧
  (∀ (O : ValuationSubring L) φ, v795747 d (O.comap (algebraMap E L)) m φ → v795747 d' O m (algebraMap K K' φ)) ∧
    ∀ (n : ℕ) (s : Fin n → K), (v359387 d m s → v359387 d' m fun j => algebraMap K K' (s j)) ∧ ∀ τ : L →+* ℂ,
      w903915 τ m (fun j => algebraMap K K' (s j)) (algebraMap K K' t) = w903915 (τ.comp (algebraMap E L)) m s t

def w394537 : Prop := w114477 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => ∀ h : ℝ,
  w748890 d' (algebraMap K K' t) m (finrank E L * h) → w748890 d t m h

def w953105 : Prop := w114477 fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => w786310 d → ∀ (M : Submodule (𝓞 E) K)
  (n : ℕ) (s : Fin n → K), (M : Set K) = v922057 d m → v359387 d m s → (∀ j, s j ∈ M) →
    w748890 d' (algebraMap K K' t) m (finrank E L * w924379 M m s t) ∧
      ((∃ i : L, i ^ 2 = -1) → ∀ h, w748890 d' (algebraMap K K' t) m h → finrank E L * w924379 M m s t ≤ h)

def w985652 : Prop := w032377 → Integral
def w124432 : Prop := w032377 → Integral → w558414
def w727392 : Prop := w032377 → Integral → v748001
def w470414 : Prop := w032377 → Integral → w558414 → v748001 → v768034 → w966146
def w454838 : Prop := w032377 → Integral → w558414 → v748001 → v768034 → v973028 → w966146 → w489971
def w591216 : Prop := w032377 → w085613
def w659515 : Prop := w032377 → w874743 → w377011
def w287023 : Prop := w032377 → v946474
def w184368 : Prop := w032377 → w874743 → v946474 → v768034
def w004149 : Prop := w032377 → w809516
def w214733 : Prop := w032377 → v768034 → w809516 → v992012 → v973028
def w254611 : Prop := w032377 → w305004 → w712526 → v100803
def w363488 : Prop := w032377 → v946474 → w400208 → v768034 → w535183
def w046369 : Prop := w032377 → w938593
def w359306 : Prop := w874743 → v100803 → w938593 → w394537
def w851984 : Prop := w874743 → v973028 → w535183 → v185394 → v100803 → w193962 → w938593 → w953105
def w253541 : Prop := w802590
def w008038 : Prop := w032377 → w615009
def w666398 : Prop := w032377 → v947285
def w146951 : Prop := w032377 → w802590 → w815941 → w364378
def w202852 : Prop := w032377 → Integral → w558414 → w815387 → v819083 → w280170
def w596663 : Prop := w032377 → Integral → w558414 → w815387 → v819083 → v947285 → w364378 → w280170 → w990102
def w579108 : Prop := w815387 → w990102 → w524463 → w267189

end w439130.w893729.w052580
