module
public import P.M13683
public import P.M99167
public import P.M39483
public import P.M13684

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Height Module w960567
open scoped Nat

def w421552 : Prop := w106492 fun L R _ _ _ A 𝒩 => 𝒩.w119823 → ∀ O : Subalgebra (𝓞 L) A.v777681,
  w605109 L O → (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.w461946 z ⊆ O

def w659647 : Prop := w106492 fun L R _ _ _ A 𝒩 => IsProper 𝒩.hom →
  ∀ O : ValuationSubring A.v777681, (∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O) → ∃ z, 𝒩.w461946 z ⊆ O

def w569786 (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] (O : Subalgebra (𝓞 L) K) : Prop :=
  IsLocalRing O ∧ IsFractionRing O K ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def w042521 : Prop := w106492 fun L R _ _ _ A 𝒩 => ∀ z, ∃ O : Subalgebra (𝓞 L) A.v777681,
  w569786 L O ∧ 𝒩.w461946 z = O ∧ ∀ r : R, algebraMap L _ (algebraMap R L r) ∈ O

def w894532 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (B : Subalgebra (𝓞 L) K) (ω : ⋀[K]^g Ω[K⁄L]), finrank K Ω[K⁄L] = g → w569786 L B →
    (∀ O, w605109 L O → B ≤ O → w620455 L O ω) → w620455 L B ω

def v287062 : Prop := ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L],
  ∃ (A : w864268 L) (𝒩 : w611878 A R), 𝒩.w119823 ∧ IsProper 𝒩.hom

def w142945 : Prop := ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] (a : L →+* L')
  (A : w864268 L), ∃ (A' : w864268 L') (ψ : A.v777681 →+* A'.v777681),
    w765773 a (algebraMap L _) (algebraMap L' _) ψ

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}

structure w449565 (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (T : Fin g → K) : Prop where
  smooth : w605109 L O
  above : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1
  mem : ∀ i, T i ∈ O
  indep : AlgebraicIndependent L T
  span : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
    KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)

def w567142 (K : Type) [Field K] [Algebra L K] (w : HeightOneSpectrum (𝓞 L)) (P : ∀ (L' K' : Type) [Field L']
    [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], HeightOneSpectrum (𝓞 L') → Prop) : Prop :=
  ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L'] w',
    w765773 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') → w886516 w w' →
      P L' K' w'

def w398652 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ) w
  (O : Subalgebra (𝓞 L) K) (T : Fin g → K), w449565 w O T → w567142 K w fun _ K' _ _ _ _ _ w' =>
    ∃ O', w449565 w' O' (algebraMap K K' ∘ T) ∧ ∀ x ∈ O, algebraMap K K' x ∈ O'

def w654008 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring K) (T : Fin g → K), AlgebraicIndependent L T →
  FiniteDimensional (IntermediateField.adjoin L (Set.range T)) K → w481207 w T O →
  (∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) →
  (∀ x ∈ O, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ IntermediateField.adjoin L (Set.range T)) ∧
    O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1) →
  ∃ O' : Subalgebra (𝓞 L) K, (O' : Set K) = O ∧ w449565 w O' T

def v930162 (Q : ℕ → ℕ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (g δ l : ℕ) (w : HeightOneSpectrum (𝓞 L)) (u : Fin g → K), l.Prime → (l : 𝓞 L) ∈ w.asIdeal → Q δ l →
  (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → AlgebraicIndependent L u →
  FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
  finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
    ¬w567142 K w fun L' K' _ _ _ _ _ w' => ¬∃ (u₀ : Fin g → L') (O : Subalgebra (𝓞 L') K'),
      (∀ i, w'.valuation L' (u₀ i) ≤ 1) ∧
        w449565 w' O fun i => (algebraMap K K' (u i) - algebraMap L' K' (u₀ i)) / c δ l

def w394826 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g l E : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (R : Subring K) (u : Fin g → R) (D : Fin g → Derivation L K K) (ev : R →+* L),
  l.Prime → (l : 𝓞 L) ∈ w.asIdeal → AlgebraicIndependent L (fun i => (u i : K)) → IsFractionRing R K →
  FiniteDimensional (IntermediateField.adjoin L (Set.range fun i => (u i : K))) K →
  (∀ c : L, w.valuation L c ≤ 1 → ∃ h : algebraMap L K c ∈ R, ev ⟨_, h⟩ = c) → (∀ r, w.valuation L (ev r) ≤ 1) →
  (∀ i j, D j (u i) = if i = j then (l : K) ^ E else 0) → (∀ j, ∀ r ∈ R, D j r ∈ R) →
    ∃ O : Subalgebra (𝓞 L) K, w449565 w O fun i => (u i - algebraMap L K (ev (u i))) / l ^ (E + 2)

def w871206 : Prop := v930162 (· < ·) fun _ _ => 1
def w925623 : Prop := v930162 (fun _ _ => True) fun δ l => l ^ (2 * padicValNat l δ ! + 4)

def w491875 {ι : Type} (m : w219925 L K g) (y : ι → L) (a : L) : Prop :=
  v133500 L K fun L' K' _ _ _ _ _ => ∀ c ∈ w170831 L' (𝓞 L') (m.w876779 L' K'), ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w' : HeightOneSpectrum (𝓞 L'),
      ∃ b, w'.valuation L' (c * j a) ≤ w'.valuation L' (j (y b)) ^ 2

def w217716 : Prop := ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : w935068 g M → L)
  (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
  (m m₀ : w219925 L (w508860 hM ρ) g) (a : L) (N₁ δ : ℕ),
  ρ (.X (w450659 hM)) ≠ 0 → y ≠ 0 → 0 < N₁ → w929921 hM ρ y m₀ N₁ →
  w035057 hM ρ δ → m.v489398 = algebraMap L (w508860 hM ρ) a • m₀.v489398 →
  (∀ x : w508860 hM ρ, IsAlgebraic L x → x ∈ Set.range (algebraMap L _)) →
    w491875 m y (a * (N₁ * δ ! ^ (6 * g) : ℕ))

def w705884 (m : w219925 L K g) : Prop :=
  v133500 L K fun L' K' _ _ _ _ _ => ∃ c ∈ w170831 L' (𝓞 L') (m.w876779 L' K'), c ≠ 0

def w002538 (m : w219925 L K g) (H : ℝ) : Prop :=
  v133500 L K fun L' K' _ _ _ _ _ => w249072 m (w170831 L' (𝓞 L') (m.w876779 L' K')) H

def w087402 : Prop := ∀ (g : ℕ) (L K ι : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Fintype ι]
  (m : w219925 L K g) (y : ι → L) (a : L) (N : ℕ) (b : ℝ), y ≠ 0 → a ≠ 0 → 0 < N → 0 < b → m.v703907 →
  w705884 m → w491875 m y (a * N) → (∀ s : L →+* ℂ, Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b ≤
    Real.log (m.w484065 s).toReal / 2) → w002538 m (2 * logHeight y / finrank ℚ L + Real.log N - Real.log b)

def w654503 : Prop := ∀ (g : ℕ) (K L E E' : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [Field E] [Algebra K E] [Field E'] [Algebra L E'] (ψ : E →+* E') (m : w219925 K E g) (m' : w219925 L E' g),
  w765773 (algebraMap K L) (algebraMap K E) (algebraMap L E') ψ → (∀ j, (m'.coord j : E') = ψ (m.coord j)) →
  (m'.coeff : E') = ψ m.coeff → (∀ s : L →+* ℂ, m'.w484065 s = m.w484065 (s.comp (algebraMap K L))) →
    (w705884 m' ↔ w705884 m) ∧ ∀ H, w002538 m' H → w002538 m H

def v055217 : Prop := w668437 (fun _ _ _ => 0) fun _ _ _ _ m _ => w705884 m

def w015503 (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℝ) : Prop := ∀ g : ℕ, 0 < M₀ g ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ g ∣ M →
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (y : w935068 g M → L), w046480 i (w667951 M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    w211016 L i τ M → ∀ (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F), w099430 L i τ M F ρ →
      ∀ m : w219925 L (w508860 hM ρ) g, m.v703907 → w705884 m →
        w002538 m (2 * logHeight y / finrank ℚ L + C g M)

def w817392 : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : w219925 L K g) (H : ℝ), (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) → m.v703907 →
    w002538 m H → m.w309385 ≤ ((finrank ℚ L * H : ℝ) : EReal)

def w888671 (M₁ : ℕ → ℕ → ℕ) (M₂ : ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let M := 8 * M₁ g n * M₂ g
  let D := w800876 M g d
  (g + 1) * (D * d * (D + D !)) + ∑ d' ∈ Finset.range (D * d + 1), C₁ g n M d' + C₂ g M

def w724687 : Prop := w421552 → w659647 → w042521 → w894532 → w594461
def w247410 : Prop := w158056 → w654008 → w871206
def w046419 : Prop := w654008 → w394826
def w292688 : Prop := w441746 → w394826 → w925623
def w237219 : Prop := w158056 → w299788 → w265787 → w654008 → w398652 →
  w871206 → w925623 → w217716
def w299807 : Prop := w813155 → w917187 → w838644 → w982792 →
  w008021 → w654503 → v055217
def w499134 : Prop := w217716 → w087402 → w654503 →
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), w413407 L N δ b → (∀ g, 0 < R g) →
    (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → w031275 g M hM) → w015503 (fun g => L g * R g)
      fun g M => Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M))
def w301415 : Prop := w654503 → v055217 → w279537 → w982792 →
  w008021 → w421999 → w287970 →
  ∀ M₁ M₂ C₁ (C₂ : ℕ → ℕ → ℕ), w960669.w071044 M₁ C₁ → (w015503 M₂ fun g M => C₂ g M) →
    w239330 (w888671 M₁ M₂ C₁ C₂)
def w901888 : Prop := w594461 → ∀ C, w239330 C → w094780 C
def w901816 : Prop := w398652 → w108878 → w954921 → w817392

end w439130.w611278.w681870
