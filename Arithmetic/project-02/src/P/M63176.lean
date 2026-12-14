import P.M17540

noncomputable section

open MvPolynomial w439130.V.w052580 NumberField Module Height
open scoped ENNReal

namespace w439130.w633140

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def v316879 (X : v827334 L K) : Prop := ∀ b, Algebra.Smooth L (X.w667821 b)

def w561641 (X : v827334 L K) (O : ValuationSubring K) : Prop := O ≠ ⊤ ∧ ∃ b q, (O : Set K) = X.w461946 b q

def w812490 (O : ValuationSubring K) (π : K) : Prop :=
  π ≠ 0 ∧ ∀ a, O.valuation a < 1 ↔ O.valuation a ≤ O.valuation π

def w731871 (E : IntermediateField L K) (O : ValuationSubring K) (D : ValuationSubring E) (e : ℕ) : Prop :=
  O.comap (algebraMap E K) = D ∧
    ∃ (π : K) (u : E), w812490 O π ∧ w812490 D u ∧ O.valuation (u : K) = O.valuation π ^ e

def w260606 (X : v827334 L K) (μ : ValuationSubring K → ℝ≥0∞) (E : IntermediateField L K)
    (D : ValuationSubring E) : ℝ≥0∞ := ⨅ (O) (e : ℕ) (_ : w561641 X O ∧ w731871 E O D e), e * μ O

def w014810 (Y : v827334 L K) (μ : ValuationSubring K → ℝ≥0∞) {p m : ℕ} (ω : w187923 L K p m) : Prop :=
  ∀ D, w561641 Y D →
    ∃ (u : K) (a : ℕ), w812490 D u ∧ a + m / μ D ≤ m ∧ w818004 L p m (D : Set K) (u ^ a • ω)

def w898903 (Y : v827334 L K) (μ : ValuationSubring K → ℝ≥0∞) (p : ℕ) : Prop :=
  ∃ (m : ℕ) (ω : Fin (p + 1) → w187923 L K p m), w816067 L p m ω ∧ ∀ i, w014810 Y μ (ω i)

def w099957 {E : IntermediateField L K} (X : v827334 L K) (Y : v827334 L E) : Prop :=
  ∀ b q, ∃ c, ∀ i, ((Y.x i / Y.x c : E) : K) ∈ X.w461946 b q

def w837383 (E : IntermediateField L K) : Prop := ∀ x : K, IsAlgebraic E x → x ∈ E

def w579691 (E : IntermediateField L K) : Prop := Nonempty (v827334 L E) ∧ ∃ p, 0 < p ∧ w502629 L E p ∧
  ∀ (X : v827334 L K) (Y : v827334 L E), v316879 X → v316879 Y → w099957 X Y → w898903 Y (w260606 X 1 E) p

variable (L K) in
def w287317 : Prop := ∀ E : IntermediateField L K, w837383 E → ¬ w579691 E

def v814383 (R : Set K) {ι : Type} [Fintype ι] (z : ι → K) : Set K :=
  {w | ∃ c : ι → K, (∀ i, c i ∈ R) ∧ w = ∑ i, c i * z i}

def v692533 (X : v827334 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.w667821 b)) : Set K :=
  {w | ∃ s a : X.w667821 b, s ∉ q.asIdeal ∧ a ∈ q.asIdeal ∧ (s : K) * w = a}

structure w546665 (X : v827334 L K) where
  count : ℕ
  size : ℕ
  eqn : Fin count → Fin size → MvPolynomial (Fin (X.M + 1)) L
  deg : Fin count → ℕ
  level : ℕ
  weight : Fin count → ℕ
  w124439 : 0 < level
  homogeneous : ∀ j l, (eqn j l).IsHomogeneous (deg j)
  proper : ∀ j, ∃ l, aeval X.x (eqn j l) ≠ 0

variable (L) in
def v440608 {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : K) : w187923 L K p m :=
  f • (PiTensorProduct.tprod K fun _ => w172914 L p τ : w187923 L K p m)

def w405265 (X : v827334 L K) (y : Fin (X.M + 1) → L) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e → aeval X.x G = 0 → aeval y G = 0

variable {X : v827334 L K} (Δ : w546665 X)

def w399135 (b : Fin (X.M + 1)) (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j

structure w669663 (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.w667821 b)) {n : ℕ} (z : Fin n → K)
    (ι : Fin Δ.count → Option (Fin n)) : Prop where
  parameters : v814383 (X.w461946 b q) z = v692533 X b q
  distinct : ∀ j j' i, ι j = some i → ι j' = some i → j = j'
  ideal : ∀ j, v814383 (X.w461946 b q) (w399135 Δ b j) = v814383 (X.w461946 b q) ![(ι j).elim 1 z]

def w466639 (n : ℕ) : Prop := w502629 L K n ∧ v316879 X ∧ (∀ j, Δ.weight j ≤ Δ.level) ∧
  ∀ b (q : PrimeSpectrum (X.w667821 b)), q.asIdeal.IsMaximal → ∃ (z : Fin n → K) (ι : _), w669663 Δ b q z ι

def v700469 (O : ValuationSubring K) : ℝ≥0∞ := 1 ⊔ ⨆ (j) (_ : ∃ b, (∀ i, X.x i / X.x b ∈ O) ∧
  ∀ l, O.valuation (w399135 Δ b j l) < 1), (Δ.level : ℝ≥0∞) / Δ.weight j

def w454433 (E : IntermediateField L K) : Prop := Nonempty (v827334 L E) ∧ ∃ p, 0 < p ∧ w502629 L E p ∧
  ∀ Y : v827334 L E, v316879 Y → w898903 Y (w260606 X (v700469 Δ) E) p

def w134794 : Prop := ∀ E : IntermediateField L K, w837383 E → ¬ w454433 Δ E

def w126180 (R : Set K) {n p m : ℕ} (z : Fin n → K) (ι : Fin Δ.count → Option (Fin n)) (ω : w187923 L K p m) :
    Prop := ∃ c : (Fin m → Fin p → Fin n) → K, (∀ J, c J ∈ R) ∧ ω = ∑ J, (c J / ∏ j, (ι j).elim 1 fun i =>
      z i ^ (Fintype.card {a : Fin m × Fin p // J a.1 a.2 = i} * (Δ.level - Δ.weight j) / Δ.level)) •
        (PiTensorProduct.tprod K fun e => w172914 L p (z ∘ J e) : w187923 L K p m)

def w981548 (n : ℕ) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  w816067 L p m (fun i => v440608 L m τ (f i)) ∧ ∀ i b (q : PrimeSpectrum (X.w667821 b)), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (ι : _), w669663 Δ b q z ι ∧ w126180 Δ (X.w461946 b q) z ι (v440608 L m τ (f i))

variable {F : Type} [Field F] [Algebra F L]

def w557769 [NumberField F] (S : Finset (FinitePlace F)) (y : Fin (X.M + 1) → F) : Prop :=
  w405265 X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ w ∉ S, ∀ j,
      1 ≤ (⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j ∨ ((⨆ l, w (a j l)) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j *
        (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level ≤ 1

def w653730 (T : Finset F) (y : Fin (X.M + 1) → F) : Prop :=
  w405265 X (algebraMap F L ∘ y) ∧ ∃ a : Fin Δ.count → Fin Δ.size → F,
    (∀ j l, algebraMap F L (a j l) = aeval (algebraMap F L ∘ y) (Δ.eqn j l)) ∧ ∀ O : ValuationSubring F,
      (∀ c ∈ T, c ∈ O) → ∀ j b, y b ≠ 0 → (∀ i, y i / y b ∈ O) → (∃ l, 1 ≤ O.valuation (a j l / y b ^ Δ.deg j)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ l, O.valuation (a j l / y b ^ Δ.deg j) ^ Δ.weight j ≤ O.valuation x ^ Δ.level

variable (X) in
def IsDense (P : Set (Fin (X.M + 1) → F)) : Prop := ∀ (G : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e →
  (∀ y ∈ P, aeval (algebraMap F L ∘ y) G = 0) → aeval X.x G = 0

variable (X) in
def v201908 {E : IntermediateField L K} (Y : v827334 L E) (y : Fin (X.M + 1) → F) (Q : Fin (Y.M + 1) → L) : Prop :=
  ∃ (e : ℕ) (q : Fin (Y.M + 1) → MvPolynomial (Fin (X.M + 1)) L) (c : K), ∀ i, (q i).IsHomogeneous e ∧
    aeval X.x (q i) = c * (Y.x i : K) ∧ aeval (algebraMap F L ∘ y) (q i) = Q i

variable (X) in
def w403504 {E : IntermediateField L K} (Y : v827334 L E) (G : MvPolynomial (Fin (Y.M + 1)) L)
    (P : Set (Fin (X.M + 1) → F)) : Prop :=
  {Q : Projectivization L (Fin (Y.M + 1) → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, v201908 X Y y Q.rep}.Finite

def w558216 {N : ℕ} (G : MvPolynomial (Fin N) L) (P : Set (Fin N → F)) : Prop :=
  {Q : Projectivization L (Fin N → L) | aeval Q.rep G ≠ 0 ∧ ∃ y ∈ P, ∃ c : L, Q.rep = c • (algebraMap F L ∘ y)}.Finite

def w436947 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K) (F : Type)
  [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y : Fin (X.M + 1) → F | w405265 X (algebraMap F L ∘ y)} → w287317 L K

def w494061 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K)
  (E : IntermediateField L K) (Y : v827334 L E), v316879 X → w579691 E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
      w403504 X Y G {y : Fin (X.M + 1) → F | w405265 X (algebraMap F L ∘ y)}

def w951534 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K)
  (Δ : w546665 X) (n : ℕ), w466639 Δ n →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
    IsDense X {y | w557769 Δ S y} → w134794 Δ) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
    IsDense X {y | w653730 Δ T y} → w134794 Δ

def w621581 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K)
  (Δ : w546665 X) (n : ℕ) (E : IntermediateField L K) (Y : v827334 L E), w466639 Δ n → w454433 Δ E →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      w403504 X Y G {y | w557769 Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      w403504 X Y G {y | w653730 Δ T y}

def w601879 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K)
  (Δ : w546665 X) (n : ℕ), 0 < n → w466639 Δ n → w898903 X (v700469 Δ) n →
  ∃ (G : MvPolynomial (Fin (X.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval X.x G ≠ 0 ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra F L] (S : Finset (FinitePlace F)),
      w558216 G {y | w557769 Δ S y}) ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      w558216 G {y | w653730 Δ T y}

def w730886 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Field K] [Algebra L K]
  (X : v827334 L K) (Δ : w546665 X) (n : ℕ) (E : IntermediateField L K) (Y : v827334 L E), w466639 Δ n →
  w454433 Δ E → ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ) (A : Finset L), G.IsHomogeneous g ∧
    aeval Y.x G ≠ 0 ∧ ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra F L], finrank ℚ F = d →
      (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) → ∀ (S : Finset (FinitePlace F)) y (Q : Fin (Y.M + 1) → F),
        w557769 Δ S y → v201908 X Y y (algebraMap F L ∘ Q) → aeval (algebraMap F L ∘ Q) G ≠ 0 → logHeight Q ≤
          C * (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def w828675 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : v827334 L K)
  (Δ : w546665 X) (n : ℕ), w466639 Δ n →
  (w134794 Δ ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : _), w981548 Δ n m τ f) ∧
  ∀ (E : IntermediateField L K) (p : ℕ), Nonempty (v827334 L E) → w502629 L E p → (w454433 Δ E ↔
    ∃ (m : ℕ) (τ : Fin p → E) (f : Fin (p + 1) → E), w981548 Δ n m (fun i => (τ i : K)) fun i => (f i : K))

def w952401 : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K],
  Nonempty (v827334 L K) → (w287317 L K ↔ ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
    w816067 L p m (fun i => v440608 L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
      (∀ a : L, algebraMap L K a ∈ O) → w818004 L p m (O : Set K) (v440608 L m τ (f i))) ∧
    (w287317 L K ↔ ∀ E : IntermediateField L K, ¬ w579691 E)

end w439130.w633140
