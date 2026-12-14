import P.M63176

noncomputable section

open MvPolynomial w439130.V.w052580 IntermediateField
open scoped ENNReal

namespace w439130.w633140

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def w026923 (O : ValuationSubring K) {r : ℕ} (z : Fin r → K) : Prop :=
  ∀ P : MvPolynomial (Fin r) L, P ≠ 0 → O.valuation (aeval z P) = 1

def v454792 (O : ValuationSubring K) (π : K) : Prop :=
  w812490 O π ∧ ∀ a, a ≠ 0 → ∃ j : ℤ, O.valuation a = O.valuation π ^ j

def v607959 (Y' Y : v827334 L K) : Prop := ∀ b', ∃ b, Y.w667821 b ≤ Y'.w667821 b'

def w640457 (X : v827334 L K) {E : IntermediateField L K} (Y : v827334 L E) : Prop := ∀ O, w561641 X O →
  O.comap (algebraMap E K) = ⊤ ∨ w561641 Y (O.comap (algebraMap E K))

def w101243 {n : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K) : Prop := (∀ a i, D a (z i) = if a = i then 1 else 0) ∧
  ∀ w, KaehlerDifferential.D L K w = ∑ i, D i w • KaehlerDifferential.D L K (z i)

def v015178 {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) : K := (Matrix.of fun a i => D a (y i)).det

def v882934 {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) : K := (Matrix.of fun a i => D a (u i) / u i).det

namespace w546665
variable {X : v827334 L K} (Δ : w546665 X)

variable (X) in
def empty : w546665 X :=
  ⟨0, 0, fun j => j.elim0, fun j => j.elim0, 1, fun j => j.elim0, one_pos, fun j => j.elim0, fun j => j.elim0⟩

def w148481 (O : ValuationSubring K) (j : Fin Δ.count) (z : K) : Prop := ∃ b l, (∀ i, X.x i / X.x b ∈ O) ∧
  O.valuation z = O.valuation (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) ∧
    ∀ l', O.valuation (aeval X.x (Δ.eqn j l')) ≤ O.valuation (aeval X.x (Δ.eqn j l))

def v024771 {p m : ℕ} (O : ValuationSubring K) (ω : w187923 L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K) (w501155 : Fin t → Fin m → Fin p → Option (Fin Δ.count)),
    (∀ a e i, (w501155 a e i).elim (O.valuation (z a e i) = 1) fun j => Δ.w148481 O j (z a e i) ∨
      (Δ.weight j = 0 ∧ ∃ x, Δ.w148481 O j x ∧ O.valuation x < 1)) ∧
    (∀ a, O.valuation (c a) ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z a e i) ^ (w501155 a e i).elim 0 Δ.weight) ∧
      ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => w172914 L p (z a e) : w187923 L K p m)

def w778047 {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  w816067 L p m (fun i => v440608 L m τ (f i)) ∧
    ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → Δ.v024771 O (v440608 L m τ (f i))

end w546665

def w965553 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K)
  (Δ : w546665 X) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.w778047 m τ f →
  AlgebraicIndependent L τ ∧ (∀ i, IsAlgebraic (adjoin L (Set.range τ)) (f i)) ∧
  ∃ D : Fin p → Derivation L K K, (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
    ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ adjoin L (Set.range τ ∪ Set.range f)) ∧ v882934 D u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / v882934 D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧ (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.w148481 O j x ∧ y = x ^ Δ.weight j))

def v329938 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ τ : Fin p → K, AlgebraicIndependent L τ →
    ∃ D : Fin p → Derivation L K K, ∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
  (∀ τ : Fin p → K, IsTranscendenceBasis L τ →
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (τ i)) = ⊤ ∧
      ∀ (m : ℕ) (ω : w187923 L K p m), ∃ f, ω = v440608 L m τ f) ∧
  ∀ (m : ℕ) (D : Fin p → Derivation L K K), ∃ ev : w187923 L K p m →ₗ[K] K, ∀ z : Fin m → Fin p → K,
    ev (PiTensorProduct.tprod K fun e => w172914 L p (z e)) = ∏ e, v015178 D (z e)

def w629893 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : v827334 L K),
  ∃ Y' : v827334 L K, v316879 Y' ∧ v607959 Y' Y

def w683542 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K) (n : ℕ),
  w502629 L K n → v316879 X → ∀ b, w372872 n (X.w667821 b)

def w925924 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K) (n : ℕ) b
  (q : PrimeSpectrum (X.w667821 b)), w502629 L K n → v316879 X → q.asIdeal.IsMaximal →
    ∃ z : Fin n → K, v814383 (X.w461946 b q) z = v692533 X b q

def w363542 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K) (n : ℕ) b
  (q : PrimeSpectrum (X.w667821 b)) (z : Fin n → K), q.asIdeal.IsMaximal → v814383 (X.w461946 b q) z = v692533 X b q →
    ∀ w ∈ X.w461946 b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.w461946 b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)

def w824050 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K], Nonempty (v827334 L K) → ∃ n, w502629 L K n

def w615998 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : v827334 L K) (O : ValuationSubring K),
  (∀ a : L, algebraMap L K a ∈ O) → ∃ (b : _) (q : PrimeSpectrum (X.w667821 b)), q.asIdeal.IsMaximal ∧ X.w461946 b q ⊆ O

def v342224 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : v827334 L K) (O : ValuationSubring K),
  w561641 X O → (∀ a : L, algebraMap L K a ∈ O) ∧ ∃ π, v454792 O π

def w534333 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K) (n : ℕ)
  (O : ValuationSubring K), w502629 L K n → v316879 X → w561641 X O → w556954 L n O

def w568348 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K) (n : ℕ) b
  (q : PrimeSpectrum (X.w667821 b)) (w : K), w502629 L K n → v316879 X →
  (∀ (O : ValuationSubring K) p, O ≠ ⊤ → p ≤ q → (O : Set K) = X.w461946 b p → w ∈ O) → w ∈ X.w461946 b q

def v259126 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : v827334 L K) (a : K), a ≠ 0 →
  {O | w561641 X O ∧ O.valuation a ≠ 1}.Finite

def v684367 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K) (n p : ℕ)
  (O : ValuationSubring K), w502629 L K n → w502629 L E p → w556954 L n O → O.comap (algebraMap E K) ≠ ⊤ →
    w556954 L p (O.comap (algebraMap E K))

def v687446 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (Y : v827334 L K) (T : Finset K),
  ∃ Y' : v827334 L K, v607959 Y' Y ∧ ∀ b, ∀ z ∈ T, z ∈ Y'.w667821 b ∨ z⁻¹ ∈ Y'.w667821 b

def v834387 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ) (O : ValuationSubring K)
  (y : Fin p → K), w502629 L K p → O ≠ ⊤ → (∀ a : L, algebraMap L K a ∈ O) → (∀ i, y i ∈ O) →
    ∃ (P : MvPolynomial (Fin p) L) (i : Fin p), O.valuation (aeval y P) < 1 ∧ O.valuation (aeval y (pderiv i P)) = 1

def w264127 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : v827334 L K) (p : ℕ) b
  (O : ValuationSubring K) (z : Fin (p - 1) → K), w502629 L K p → v316879 Y → O ≠ ⊤ → (∀ a ∈ Y.w667821 b, a ∈ O) →
  w026923 L O z → (∀ i, ∃ g ∈ Y.w667821 b, ∃ h ∈ Y.w667821 b, O.valuation h = 1 ∧ z i = g / h) → w561641 Y O

def w951122 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K)
  (E : IntermediateField L K) (Y : v827334 L E) (n p : ℕ), w502629 L K n → w502629 L E p → v316879 X →
  ∃ T : Finset K, 0 ∉ T ∧ ∀ O, w561641 X O → (∀ a ∈ T, O.valuation a = 1) →
    (∀ i, O.valuation (Y.x i : K) = 1) ∧ ∃ σ : Fin (p - 1) → Fin (Y.M + 1), w026923 L O fun i => (Y.x (σ i) : K)

def w447817 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K)
  (E : IntermediateField L K), v316879 X → Nonempty (v827334 L E) → ∃ Y : v827334 L E, v316879 Y ∧ w640457 X Y

def w806029 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K) (n : ℕ) b
  (q : PrimeSpectrum (X.w667821 b)) (z : Fin n → K), w502629 L K n → q.asIdeal.IsMaximal →
  v814383 (X.w461946 b q) z = v692533 X b q → ∃ D : Fin n → Derivation L K K, w101243 D z ∧
    ∀ p ≤ q, ∀ i, ∀ w ∈ X.w461946 b p, D i w ∈ X.w461946 b p

def v120403 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n p m : ℕ)
  (D : Fin n → Derivation L K K) (z : Fin n → K) (τ : Fin p → K) (f : K), w101243 D z → v440608 L m τ f =
    ∑ J : Fin m → Fin p → Fin n, ((f * ∏ e, v015178 (D ∘ J e) τ) / (p.factorial : K) ^ m) •
      (PiTensorProduct.tprod K fun e => w172914 L p (z ∘ J e) : w187923 L K p m)

def v887503 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p : ℕ)
  (τ y : Fin p → E), IsTranscendenceBasis L τ → ∃ j : E, w172914 L p y = j • w172914 L p τ ∧
    ∀ D : Fin p → Derivation L K K, v015178 D (fun i => (y i : K)) = j * v015178 D fun i => (τ i : K)

def w077118 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (f : Fin (p + 1) → E), AlgebraicIndependent L τ → (w816067 L p m (fun i => v440608 L m τ (f i)) ↔
    w816067 L p m fun i => v440608 L m (fun a => (τ a : K)) (f i : K))

def w543340 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (g : E) (S : Set E), IsTranscendenceBasis L τ → w818004 L p m S (v440608 L m τ g) →
  ∃ (t : ℕ) (c : Fin t → E) (y : Fin t → Fin m → Fin p → E), (∀ a, c a ∈ S) ∧ (∀ a e i, y a e i ∈ S) ∧
    ∀ D : Fin m → Fin p → Derivation L K K,
      g * ∏ e, v015178 (D e) (fun i => (τ i : K)) = ∑ a, c a * ∏ e, v015178 (D e) fun i => (y a e i : K)

def Order : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p e : ℕ)
  (O : ValuationSubring K) (π : K) (u : E) (D : Fin p → Derivation L K K) (y : Fin p → E), w502629 L E p →
  (∀ a : L, algebraMap L K a ∈ O) → w812490 O π → w812490 (O.comap (algebraMap E K)) u →
  O.valuation (u : K) = O.valuation π ^ e → (∀ a, ∀ w ∈ O, D a w ∈ O) → (∀ i, (y i : K) ∈ O) →
    O.valuation (v015178 D fun i => (y i : K)) * O.valuation π ≤ O.valuation (u : K) ∧
      ((∀ a, D a π = 0) → O.valuation (v015178 D fun i => (y i : K)) ≤ O.valuation (u : K))

def w168388 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K)
  (Δ : w546665 X) (n : ℕ) b (q : PrimeSpectrum (X.w667821 b)) (z : Fin n → K) ι (D : Fin n → Derivation L K K)
  (O : ValuationSubring K), w669663 Δ b q z ι → w101243 D z → w561641 X O → X.w461946 b q ⊆ O →
  (∀ a, ∀ w ∈ O, D a w ∈ O) → v700469 Δ O = 1 ∨
    ∃ j i, ι j = some i ∧ w812490 O (z i) ∧ v700469 Δ O = (Δ.level : ℝ≥0∞) / Δ.weight j

def w984868 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K) (Δ : w546665 X)
  (n p m : ℕ) (E : IntermediateField L K) (Y : v827334 L E) (τ : Fin p → E) (g : E) b (q : PrimeSpectrum (X.w667821 b))
  (z : Fin n → K) ι, w466639 Δ n → w640457 X Y → IsTranscendenceBasis L τ →
  w014810 Y (w260606 X (v700469 Δ) E) (v440608 L m τ g) → q.asIdeal.IsMaximal →
  w669663 Δ b q z ι → w126180 Δ (X.w461946 b q) z ι (v440608 L m (fun a => (τ a : K)) (g : K))

def w143029 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : v827334 L K) (Δ : w546665 X)
  (n p m : ℕ) b (q : PrimeSpectrum (X.w667821 b)) (z : Fin n → K) ι (ω : w187923 L K p m) (O : ValuationSubring K),
  (∀ j, Δ.weight j ≤ Δ.level) → w669663 Δ b q z ι → w126180 Δ (X.w461946 b q) z ι ω → X.w461946 b q ⊆ O →
    Δ.v024771 O ω

def w651519 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K) (u c : K)
  (w : Fin p → K), v454792 O u → (∀ i, w i ≠ 0) → O.valuation c ≤ O.valuation u ^ m →
    w818004 L p m (O : Set K) (v440608 L m w (c / (∏ i, w i) ^ m))

def w542570 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K)
  (Δ : w546665 X) (p m : ℕ) (E : IntermediateField L K) (Y : v827334 L E) (τ : Fin p → E) (f : Fin (p + 1) → E),
  w502629 L E p → Δ.w778047 m (fun a => (τ a : K)) (fun i => (f i : K)) →
    ∀ i, w014810 Y (w260606 X (v700469 Δ) E) (v440608 L m τ (f i))

def w527164 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (v827334 L K) → Nonempty (v827334 L E)

def w951984 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K) (Δ : w546665 X)
  (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.w778047 m τ f → ∃ (E : IntermediateField L K)
    (τ₀ : Fin p → E) (f₀ : Fin (p + 1) → E), Nonempty (v827334 L E) ∧ w837383 E ∧
      IsTranscendenceBasis L τ₀ ∧ (∀ a, (τ₀ a : K) = τ a) ∧ ∀ i, (f₀ i : K) = f i

def w917984 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K)
  (E : IntermediateField L K), w579691 E → w454433 (w546665.empty X) E

def w953299 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K) (Δ : w546665 X)
  (n p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), w466639 Δ n →
    (w981548 Δ n m τ f ↔ Δ.w778047 m τ f)

def w955095 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (t : K), Transcendental L t →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → O.valuation (t ^ 6 - 1) < 1 →
    ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) → w579691 (adjoin L {t})

end w439130.w633140
