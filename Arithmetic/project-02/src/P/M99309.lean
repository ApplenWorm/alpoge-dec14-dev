import P.M76473
import P.M58392

noncomputable section
namespace w439130.w285463
open w705092 CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open LaurentSeries (derivative)
open scoped LaurentSeries TensorProduct ENNReal

section
variable {k : Type} (K : Type) [Field k] [Field K] [Algebra k K]

abbrev v106995 (σ : k →+* ℂ) : Type := {χ : K →+* ℂ // χ.comp (algebraMap k K) = σ}

variable {K} in
def w588337 (σ : k →+* ℂ) (m : ℕ) (s t : K) : ℝ≥0∞ :=
  ∫⁻ T : ℂ, ∑' χ : {χ : v106995 K σ // χ.1 t = T}, ‖χ.1.1 s‖ₑ ^ (2 / m : ℝ)

end

def w403514 (P : ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], Prop) : Prop :=
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K], w199692 F K → P F K

def w566902 (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : K →ₐ[F] F⸨X⸩) (_ : K) (_ : ℕ),
    Prop) : Prop := w403514 fun F K _ _ _ _ => ∀ (j : K →ₐ[F] F⸨X⸩) (t : K) (m : ℕ), (∃ z, (j z).order = 1) →
  Transcendental F t → 0 < m → P j t m

def v782116 : Prop := w403514 fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t y u d : K) (χ₀ : v106995 K σ),
  Transcendental F t → IntermediateField.adjoin F {t, y} = ⊤ → D F K u = d • D F K t →
  ∃ (U V : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧ DifferentiableOn ℂ f U ∧
    (∀ χ : v106995 K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 u = f (χ.1 t) ∧ χ.1 d = deriv f (χ.1 t)) ∧
      ∀ z ∈ U, (∀ p : Polynomial F, p.eval₂ σ z = 0 → p = 0) → ∃ χ : v106995 K σ, χ.1 t = z ∧ χ.1 y ∈ V

def w823593 : Prop := w403514 fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (t u s d : K), Transcendental F t → d ≠ 0 →
  D F K u = d • D F K t → ∃ (M : ℕ → Set ℂ) (f f' h : ℕ → ℂ → ℂ) (e : v106995 K σ ≃ Σ n, M n),
    (∀ n, MeasurableSet (M n) ∧ Set.InjOn (f n) (M n) ∧ ContinuousOn (h n) (M n) ∧ ContinuousOn (f' n) (M n) ∧
      ∀ z ∈ M n, HasDerivAt (f n) (f' n z) z) ∧ ∀ χ, χ.1 t = (e χ).2 ∧ χ.1 u = f (e χ).1 (e χ).2 ∧
        χ.1 d = f' (e χ).1 (e χ).2 ∧ χ.1 s = h (e χ).1 (e χ).2

def w899582 : Prop := w403514 fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (m : ℕ) (t u s d : K), 0 < m →
  Transcendental F t → D F K u = d • D F K t → w588337 σ m s u = w588337 σ m (s * d ^ m) t

def w374779 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (σ : F →+* ℂ) (m : ℕ)
  (s t : C.field), C.v296260 σ m s t = w588337 σ m s t

def w177257 : Prop := w070431 fun k K _ _ _ => ∀ (t : K) (m : ℕ), w903725 k t →
  (Function.Bijective fun s : K => s • v440608 k m (D k K t)) ∧
    ∀ d : Fin m → K, (tprod K fun i => d i • D k K t) = (∏ i, d i) • v440608 k m (D k K t)

def v887503 : Prop := w566902 fun {F K} _ _ _ _ j t _ => derivative F (j t) ≠ 0 ∧
  ∀ u d : K, D F K u = d • D F K t ↔ derivative F (j u) = j d * derivative F (j t)

def w365752 : Prop := w566902 fun {F K} _ _ _ _ j t m => ∀ (σ : F →+* ℂ) (s : K),
  w681354 m (w801563 j) (j s * derivative F (j t) ^ m) σ ↔ w588337 σ m s t ≤ 1

def w679601 : Prop := w566902 fun {F K} _ _ _ _ j t m => ∀ (v : AbsoluteValue F ℝ) (s : K),
  w947869 m (w801563 j) (j s * derivative F (j t) ^ m) v ↔ w931088 (s • v440608 F m (D F K t)) v

def w203065 : Prop := w070431 fun k K _ _ _ => ∀ (A : Subalgebra k K) (W : ValuationSubring K), w967832 A →
  (A : Set K) ⊆ W → ∃ z ∈ A, w903725 k z ∧ ∀ (m : ℕ) (s : K),
    s • v440608 k m (D k K z) ∈ w108540 k m (W : Set K) ↔ s ∈ W

def w317210 : Prop := w566902 fun {F K} _ _ _ _ j t m => ∀ s : K,
  s • v440608 F m (D F K t) ∈ w108540 F m {f | 0 ≤ (j f).order} ↔ ∀ n < 0, (j s * derivative F (j t) ^ m).coeff n = 0

def w206388 : Prop := w566902 fun {F K} _ _ _ _ j t m => ∀ (n : ℕ) (χ : Fin n → w801563 j →ₐ[F] F)
  (P : Fin n → ValuationSubring K), (∀ i, Over F (P i) ∧ ∀ f (c : w801563 j), j f = c.1 →
    (P i).valuation (f - algebraMap F K (χ i c)) < 1) → ∀ η, w939771 m χ η ↔ ∃ s, η = j s * derivative F (j t) ^ m ∧
      ∀ W ∉ Set.range P, Over F W → s • v440608 F m (D F K t) ∈ w108540 F m (W : Set K)

def w654802 : Prop := ∀ (F : Type) [Field F] (C : w285463 F) (x : C.v294081) j, w877088 x j →
  (∀ t, w992691 x t ↔ (j t).order = 1) ∧
    ∀ s a, w593040 x.v903378 (s - algebraMap F _ a) ↔ 0 ≤ (j s).order ∧ (j s).coeff 0 = a

def w530510 : Prop := w538759 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ φ : K, Transcendental k φ →
  v911682 k' (algebraMap K K' φ) = Algebra.adjoin k' (algebraMap K K' '' v911682 k φ)

def w931699 : Prop := w538759 fun k K k' K' _ _ _ _ _ _ _ _ _ _ _ => ∀ j : K →ₐ[k] k⸨X⸩,
  (∃ z, (j z).order = 1) → ∃ j' : K' →ₐ[k'] k'⸨X⸩, (∀ f, j' (algebraMap K K' f) = (j f).map (algebraMap k k')) ∧
    w801563 j' = v973109 (w801563 j) k' ∧ ∀ W : ValuationSubring K',
      (∀ f, algebraMap K K' f ∈ W ↔ 0 ≤ (j f).order) → ∀ f, f ∈ W ↔ 0 ≤ (j' f).order

def w472705 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : w285463 F) (C' : w285463 E) (p : C'.X ⟶ C.X), v624124 p → ∃ i : C.field →+* C'.field,
    (∀ a, i (algebraMap F _ a) = algebraMap E _ (algebraMap F E a)) ∧ IntermediateField.adjoin E (Set.range i) = ⊤ ∧
      ∀ y f, (i f ∈ w461946 y ↔ f ∈ w461946 (p y)) ∧ (w593040 y (i f) ↔ w593040 (p y) f)

def w885462 : Prop := ∀ (F : Type) [Field F] (P : Pair F) (n : ℕ),
  Function.Injective (v294081.v903378 (C := P.C)) ∧ (P.Δ.card = n ∧ P.v838020 = n ↔
    ∃ y : Fin n → P.C.v294081, Function.Injective y ∧ (P.Δ : Set P.C.X) = .range fun i => (y i).v903378)

end w439130.w285463
