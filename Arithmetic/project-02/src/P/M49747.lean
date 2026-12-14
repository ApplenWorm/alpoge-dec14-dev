import P.M14867
import P.M83913

noncomputable section

open NumberField Module MeasureTheory Metric
open scoped LaurentSeries

namespace w439130.w705092.w738162
open w541206 w541206.v476208

def w060579 {F : Type} [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g

def w496447 {E : Type} [Field E] (A : Subalgebra E E⸨X⸩) (S : Set E) (k : ℕ) (y z : E⸨X⸩) : Prop := y ∈ A ∧ z ∈ A ∧
  w371391 k y ∧ w371391 (k + 1) z ∧ v804745 S y ∧ v804745 S z ∧ ∀ a ∈ A, IsIntegral (Algebra.adjoin E {y}) a ∧
    ∃ c ∈ Algebra.adjoin E {y}, c ≠ 0 ∧ c * a ∈ Algebra.adjoin E {y, z}

def w209100 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E), 0 < g → w060579 g A → w374000 g v ι μ →
  ∃ (Ψ : F⸨X⸩ →+* E⸨X⸩) (J y z : E⸨X⸩), (∀ a : A, Ψ a.1 = ι a) ∧
    (∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) ∧
    (∀ (m : ℕ) (f : F⸨X⸩), (∀ n < 0, f.coeff n = 0) → (∀ n < 0, (Ψ f * J ^ m).coeff n = 0) ∧
      (Ψ f * J ^ m).coeff 0 = μ ^ m * algebraMap F E (f.coeff 0)) ∧
    w496447 (Algebra.adjoin E (Set.range ι)) {a | v a ≤ 1} (2 * g) y z

def w973381 : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : FinitePlace E),
  ∃ (B : Subalgebra E E⸨X⸩) (O : ValuationSubring E⸨X⸩), (∀ f, f ∈ B ↔ ∃ c, v804745 {a | w a ≤ c} f) ∧
    (∀ f ∈ B, f ∈ O ↔ v804745 {a | w a ≤ 1} f) ∧ (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧
    (∀ f ∈ B, LaurentSeries.derivative E f ∈ B) ∧
    ∀ u ∈ Subfield.closure (B : Set E⸨X⸩), LaurentSeries.derivative E u / u ∈ O

def w680302 : Prop := ∀ (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E] (g m : ℕ)
  (A : Subalgebra F F⸨X⸩) (v : AbsoluteValue F ℝ) (w : FinitePlace E) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g →
  0 < m → w060579 g A → (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → w374000 g w.1 ι μ → w183589 m A η →
    w947869 m A η v → w (μ ^ m * algebraMap F E (η.coeff 0)) ≤ 1

def w225677 : Prop := ∃ (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ), (∀ f, v804745 {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (ball 0 1))

def w098607 : Prop := ∀ (k : ℕ) (y z : ℂ⸨X⸩) (s s' a b : ℂ), w371391 k y → w371391 (k + 1) z →
  v804745 {a | ‖a‖ ≤ 1} y → v804745 {a | ‖a‖ ≤ 1} z → (∀ t ∈ ({s, s'} : Set ℂ), t ∈ ball (0 : ℂ) (1 / 50) \ {0} ∧
    HasSum (fun n : ℤ => y.coeff n * t ^ n) a ∧ HasSum (fun n : ℤ => z.coeff n * t ^ n) b) → s = s'

def w338152 : Prop := (∀ (f : ℂ → ℂ) (r p : ℝ), 0 < r → 0 < p → DifferentiableOn ℂ f (ball 0 r) →
    ‖f 0‖ₑ ^ p * ENNReal.ofReal (r ^ 2) ≤ ∫⁻ s in ball (0 : ℂ) r, ‖f s‖ₑ ^ p) ∧
  ∀ (φ : ℂ → ℂ) (G : ℂ → ENNReal) (U : Set ℂ), IsOpen U → DifferentiableOn ℂ φ U → AEMeasurable G (volume.restrict U) →
    ∫⁻ s in U, G s * ‖deriv φ s‖ₑ ^ 2 ≤ ∫⁻ T : ℂ, ∑' s : {s // s ∈ U ∧ φ s = T}, G s

def w534191 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g m : ℕ) (A : Subalgebra F F⸨X⸩)
  (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (η : F⸨X⸩), 0 < g → 0 < m → w060579 g A →
  w374000 g (InfinitePlace.mk σ).1 ι μ → w183589 m A η → w681354 m A η (σ.comp (algebraMap F E)) →
    ‖σ (μ ^ m * algebraMap F E (η.coeff 0))‖ ≤ 50 ^ m

def w262670 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  (∀ a : InfinitePlace F → ℝ, ∑ w : InfinitePlace E, w.mult * a (w.comap (algebraMap F E)) =
    finrank F E * ∑ v : InfinitePlace F, v.mult * a v) ∧ ∃ r : FinitePlace E → FinitePlace F,
    (∀ w a, w (algebraMap F E a) ≤ 1 ↔ r w a ≤ 1) ∧ ∀ a : FinitePlace F → F, {v : FinitePlace F | v (a v) ≠ 1}.Finite →
      {w : FinitePlace E | w (algebraMap F E (a (r w))) ≠ 1}.Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a (r w)))) = finrank F E * ∑ᶠ v : FinitePlace F, Real.log (v (a v))

def BaseChange : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (h : ℝ), w060579 g A → w060579 g (v973109 A E) ∧
    (w493557 g A h → w493557 g (v973109 A E) (finrank F E * h))

def w645567 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ), 0 < g →
  0 < m → w060579 g A → w493557 g A h → w630947 m A (m * (h + 4 * finrank ℚ F))

def w106936 : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → w803467 g r ε B → w466439 g r ε (B + 4 * r)

def w449156 : Prop := v174840 → w209100

def w382279 : Prop := w209100 → w973381 → w680302

def w185995 : Prop := w209100 → w225677 → w098607 → w338152 → w534191

def w162839 : Prop := v174840 → w262670 → BaseChange

def w608891 : Prop := w680302 → w534191 → w262670 → w645567

def w778887 : Prop := BaseChange → w645567 → w106936

structure w836271 : Prop where
  w827627 : w973381
  convergent : w225677
  w104849 : w098607
  w453110 : w338152
  w683356 : w262670
  pull : w449156
  w713865 : w382279
  w195581 : w185995
  baseChange : w162839
  w153940 : w608891
  w496875 : w778887

theorem w836271.top (s : w836271) (c : v174840) :
    w106936 := by
  have pull := s.pull c
  have w713865 := s.w713865 pull s.w827627
  have w195581 := s.w195581 pull s.convergent s.w104849 s.w453110
  have baseChange := s.baseChange c s.w683356
  have w153940 := s.w153940 w713865 w195581 s.w683356
  have w496875 := s.w496875 baseChange w153940
  exact w496875

end w439130.w705092.w738162
