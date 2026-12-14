import P.M17540
import P.M53298

noncomputable section

open MvPolynomial w439130.V w439130.V.w052580 NumberField Module

namespace w439130.w733592

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable (k) in
def v440608 {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : K) : w187923 k K p m :=
  f • (PiTensorProduct.tprod K fun _ => w172914 k p τ : w187923 k K p m)

variable (k K) in
def w287582 : Prop := ¬ ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
  w816067 k p m (fun i => v440608 k m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
    (∀ a : k, algebraMap k K a ∈ O) → w818004 k p m (O : Set K) (v440608 k m τ (f i))

def w436947 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w475708 k) (F : Type) [Field F]
  [NumberField F] [Algebra k F], ¬ V.w023794 F → w287582 k V.v777681

structure w546665 (Y : v827334 k K) where
  count : ℕ
  size : ℕ
  eqn : Fin count → Fin size → MvPolynomial (Fin (Y.M + 1)) k
  deg : Fin count → ℕ
  level : ℕ
  weight : Fin count → ℕ
  w124439 : 0 < level
  homogeneous : ∀ j l, (eqn j l).IsHomogeneous (deg j)
  proper : ∀ j, ∃ l, aeval Y.x (eqn j l) ≠ 0

namespace w546665
variable {Y : v827334 k K} (Δ : w546665 Y)

def w148481 (O : ValuationSubring K) (j : Fin Δ.count) (z : K) : Prop := ∃ b l, (∀ i, Y.x i / Y.x b ∈ O) ∧
  O.valuation z = O.valuation (aeval Y.x (Δ.eqn j l) / Y.x b ^ Δ.deg j) ∧
    ∀ l', O.valuation (aeval Y.x (Δ.eqn j l')) ≤ O.valuation (aeval Y.x (Δ.eqn j l))

def v024771 {p m : ℕ} (O : ValuationSubring K) (ω : w187923 k K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K) (w501155 : Fin t → Fin m → Fin p → Option (Fin Δ.count)),
    (∀ a e i, (w501155 a e i).elim (O.valuation (z a e i) = 1) fun j => Δ.w148481 O j (z a e i) ∨
      (Δ.weight j = 0 ∧ ∃ x, Δ.w148481 O j x ∧ O.valuation x < 1)) ∧
    (∀ a, O.valuation (c a) ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z a e i) ^ (w501155 a e i).elim 0 Δ.weight) ∧
      ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => w172914 k p (z a e) : w187923 k K p m)

def w778047 {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  w816067 k p m (fun i => v440608 k m τ (f i)) ∧
    ∀ i (O : ValuationSubring K), (∀ a : k, algebraMap k K a ∈ O) → Δ.v024771 O (v440608 k m τ (f i))

def w388305 {F : Type} [Field F] [NumberField F] [Algebra k F] (y : Fin (Y.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∃ j, (⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j < 1 ∧
    1 < ((⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j) ^ Δ.weight j *
      (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ Δ.level

def w233150 {F : Type} [Field F] [NumberField F] [Algebra k F] (y : Fin (Y.M + 1) → F) : ℝ :=
  ∑ᶠ (w : FinitePlace F) (_ : Δ.w388305 y w), Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)

end w546665

def w405265 (Y : v827334 k K) {F : Type} [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F) : Prop :=
  y ≠ 0 ∧ ∀ (G : MvPolynomial (Fin (Y.M + 1)) k) (e : ℕ), G.IsHomogeneous e → aeval Y.x G = 0 → aeval y G = 0

def w151512 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : v827334 k K)
  (Δ : w546665 Y) (p m e : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) (q : Fin (p + 1) → MvPolynomial (Fin (Y.M + 1)) k)
  (c : K), Δ.w778047 m τ f → (∀ i, (q i).IsHomogeneous e ∧ aeval Y.x (q i) = c * f i) → ∀ ε > (0 : ℝ),
    ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧ ∀ d, ∃ C : ℝ,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d → ∀ y : Fin (Y.M + 1) → F, w405265 Y y →
        aeval y G ≠ 0 → Height.logHeight (fun i => aeval y (q i)) ≤
          (1 + ε) * m * Δ.w233150 y + C * (1 + Real.log |(discr F : ℝ)|)

def w635156 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : v827334 k K)
  (Δ : w546665 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.w778047 m τ f →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (FinitePlace F)),
      ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
        ∀ y : Fin (Y.M + 1) → F, w405265 Y y → (∀ w, Δ.w388305 y w → w ∈ S) → aeval y G = 0

variable (k) in
def w628129 (y : K) : Ω[K⁄k] := y⁻¹ • KaehlerDifferential.D k K y

variable (k) in
def v922057 (O : ValuationSubring K) (E : Set K) : Submodule O Ω[K⁄k] := Submodule.span O (w628129 k '' E)

variable (k) in
def w756942 (O : ValuationSubring K) (l : K → ℚ) (E : Set K) : Submodule O (Ω[K⁄k] × K) := Submodule.span O
  ((fun y => (w628129 k y, (l y : K))) '' (E \ {0}) ∪ (fun c => (0, c)) '' {c | O.valuation c < 1})

def w030926 (O : ValuationSubring K) (l : K → ℚ) : Prop :=
  (∀ x y, x ≠ 0 → y ≠ 0 → l (x * y) = l x + l y) ∧ ∀ x, O.valuation x = 1 → l x = 0

def w312072 : Prop := ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [Algebra K E] [IsScalarTower k K E] [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E),
  (∀ a : k, algebraMap k E a ∈ O) → ∀ y : E, (∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ y = y) →
    w628129 k y ∈ v922057 k O (Set.range (algebraMap K E))

def w104801 : Prop := ∀ (k K E : Type) [Field k] [CharZero k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  [Algebra K E] [IsScalarTower k K E] [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E),
  (∀ a : k, algebraMap k E a ∈ O) → (∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O) → ∀ y : E,
    w628129 k y ∈ v922057 k O (Set.range (algebraMap K E))

def w583400 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (E : IntermediateField k L) (y : L), (∀ a : k, algebraMap k L a ∈ O) → IsAlgebraic E y →
    w628129 k y ∈ v922057 k O E

def w446477 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (l : L → ℚ) (E : IntermediateField k L) (y : L), (∀ a : k, algebraMap k L a ∈ O) →
    w030926 O l → y ≠ 0 → IsAlgebraic E y → (w628129 k y, (l y : L)) ∈ w756942 k O l E

variable (k) in
def w427842 (O : ValuationSubring K) (l : K → ℚ) (E T : Set K) (r : (Ω[K⁄k] × K) →ₗ[K] Ω[K⁄k] × K) : Prop :=
  (∀ y ∈ E, ∀ c, r (KaehlerDifferential.D k K y, c) = (KaehlerDifferential.D k K y, c)) ∧
    ∀ z ∈ T, z ≠ 0 → r (w628129 k z, (l z : K)) ∈ w756942 k O l E

def w401509 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (O : ValuationSubring L)
  (l : L → ℚ) (E : IntermediateField k L) [IsAlgClosed E] (t : L) (T : Finset L), (∀ a : k, algebraMap k L a ∈ O) →
    w030926 O l → Transcendental E t → (∀ z ∈ T, z ∈ IntermediateField.adjoin E {t}) → ∃ r, w427842 k O l E T r

def w111525 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
  (O : ValuationSubring L) (l : L → ℚ) (E : IntermediateField k L) (T : Finset L), (∀ a : k, algebraMap k L a ∈ O) →
    w030926 O l → ∃ r, w427842 k O l E T r

def v882934 {p : ℕ} (D : Fin p → Derivation k K K) (u : Fin p → K) : K := (Matrix.of fun a i => D a (u i) / u i).det

def v893284 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (O : ValuationSubring K)
  (E : IntermediateField k K) (p : ℕ) (τ : Fin p → E) (T : Finset K), (∀ a : k, algebraMap k K a ∈ O) →
  IsTranscendenceBasis k τ → ∃ (u : Fin p → K) (D : Fin p → Derivation k K K), (∀ i, u i ∈ E) ∧
    (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧ v882934 D u ≠ 0 ∧ ∀ z : Fin p → K, (∀ i, z i ∈ T) →
      O.valuation (v882934 D z) ≤ O.valuation (v882934 D u) ∧ ((∃ i, O.valuation (u i) ≠ 1) →
        (∀ i, O.valuation (z i) = 1) → O.valuation (v882934 D z) < O.valuation (v882934 D u))

def v719383 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p : ℕ),
  (∀ τ : Fin p → K, w172914 k p τ ≠ 0 → AlgebraicIndependent k τ) ∧ ∀ (m : ℕ) (D : Fin p → Derivation k K K),
    ∃ ev : w187923 k K p m →ₗ[K] K, ∀ z : Fin m → Fin p → K,
      ev (PiTensorProduct.tprod K fun e => w172914 k p (z e)) = ∏ e, (Matrix.of fun a i => D a (z e i)).det

def v071225 : Prop := ∀ (K ι : Type) [Field K] (A B : ι → Finset K),
  (∀ O : ValuationSubring K, ∃ i, (∀ a ∈ A i, a ∈ O) ∧ ∀ b ∈ B i, O.valuation b < 1) →
    ∃ s : Finset ι, ∀ O : ValuationSubring K, ∃ i ∈ s, (∀ a ∈ A i, a ∈ O) ∧ ∀ b ∈ B i, O.valuation b < 1

def w376600 : Prop := ∀ (K F : Type) [Field K] [Field F] (z : v294081 K F) (w : AbsoluteValue F ℝ),
  IsNonarchimedean w → ∃ O : ValuationSubring K, ∀ a ∈ z.A,
    (a ∈ O ↔ w (z.val a) ≤ 1) ∧ (O.valuation a < 1 ↔ w (z.val a) < 1)

def w115967 : Prop := ∀ (K B : Type) [Field K] [CharZero K] [Fintype B] (g : B → K) (f : K), (∀ β, g β ≠ 0) →
  (∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∃ β, f / g β ∈ O) → ∃ (G : Finset K) (N C : ℕ), 0 < N ∧
    ∀ (F : Type) [Field F] [CharZero F] (z : v294081 K F), (∀ a ∈ G, a ∈ z.A) → ∀ w : AbsoluteValue F ℝ,
      w N * w (z.val f) ≤ C * ⨆ β, w (z.val (g β))

def v696127 {p : ℕ} (τ : Fin p → K) (f : Fin (p + 1) → K) (P : w351061.Pair) (ι : P.K →+* K) (h : P.n = p)
    (τ₀ : Fin P.n → P.K) (f₀ : Fin (p + 1) → P.K) : Prop := (∀ a : k, algebraMap k K a ∈ ι.range) ∧
  (∀ i, ι (τ₀ i) = τ (i.cast h)) ∧ (∀ i, ι (f₀ i) = f i) ∧ IsTranscendenceBasis ℚ τ₀ ∧
    ∀ a i, P.w107538 a (τ₀ i) = if a = i then 1 else 0

def v304901 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : v827334 k K)
  (Δ : w546665 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.w778047 m τ f →
    ∃ P ι h τ₀ f₀, v696127 (k := k) τ f P ι h τ₀ f₀

def w848776 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : v827334 k K)
  (Δ : w546665 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) P ι h τ₀ f₀, Δ.w778047 m τ f →
  v696127 (k := k) τ f P ι h τ₀ f₀ → ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
    ∃ (u : Fin P.n → P.K) (y : K), P.w965591 u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / ι (P.w965591 u) ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (ι (u i)) = 1) ∧ y = 1) ∨ ∃ x, O.valuation x < 1 ∧
        (y = x ^ Δ.level ∨ ∃ j, Δ.w148481 O j x ∧ y = x ^ Δ.weight j))

def w634168 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : v827334 k K)
  (Δ : w546665 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) P ι h τ₀ f₀, Δ.w778047 m τ f →
  v696127 (k := k) τ f P ι h τ₀ f₀ → ∃ (r : ℕ) (u : Fin r → Fin P.n → P.K) (G : Finset K) (C : ℝ),
    (∀ β, P.w965591 (u β) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : v294081 K F),
      (∀ a ∈ G, a ∈ z.A) → (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) → ∃ a b,
        Height.logHeight (fun i => z.val (f i)) ≤
          m * w449595 (fun β => z.val (ι (P.w965591 (u β)))) (fun β i => z.val (ι (u β i))) a b +
            m * Δ.w233150 (fun i => z.val (Y.x i)) + C * finrank ℚ F

def w372801 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] (Y : v827334 k K)
  (Δ : w546665 Y) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.w778047 m τ f → ∀ ε > (0 : ℝ),
    ∃ G : Finset K, ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F = d →
      ∀ z : v294081 K F, (∀ a ∈ G, a ∈ z.A) → (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) →
        Height.logHeight (fun i => z.val (f i)) ≤
          (1 + ε) * m * Δ.w233150 (fun i => z.val (Y.x i)) + C * (1 + Real.log |(discr F : ℝ)|)

def w170853 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : v827334 k K) (T : Finset K),
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) k) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [Algebra k F] (y : Fin (Y.M + 1) → F), w405265 Y y → aeval y G ≠ 0 → ∃ z : v294081 K F,
      (∀ a ∈ T, a ∈ z.A) ∧ (∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) ∧
        ∀ i, Y.x i ∈ z.A ∧ y i = y 0 * z.val (Y.x i)

def v249888 : Prop := w389554 Set.univ fun C L => C * (1 + L)

end w439130.w733592
