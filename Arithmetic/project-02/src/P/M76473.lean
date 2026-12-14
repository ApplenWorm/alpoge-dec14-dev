import P.M06154

noncomputable section
namespace w439130.w285463
open w705092 CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)

def v440608 (ω : Ω[K⁄k]) : ⨂[K]^m Ω[K⁄k] := tprod K fun _ => ω

def w108540 (A : Set K) : Submodule k (⨂[K]^m Ω[K⁄k]) :=
  Submodule.span k {ω | ∃ c ∈ A, ∃ u : Fin m → K, (∀ i, u i ∈ A) ∧ ω = c • tprod K fun i => D k K (u i)}

variable {k m} in
def w931088 (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop := ∀ W : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u : K, ω = c • v440608 k m (u⁻¹ • D k K u)

end

def w271602 {X : Scheme.{0}} [IsIntegral X] (p : Spec (.of ℂ) ⟶ X) (f : X.functionField) (z : ℂ) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z

variable {F : Type} [Field F] (C : w285463 F)

def w112251 (T : Set C.X) (m : ℕ) : Submodule F (⨂[C.field]^m Ω[C.field⁄F]) :=
  ⨅ y ∉ T, w108540 F m (w461946 y)

def v296260 (σ : F →+* ℂ) (m : ℕ) (s t : C.field) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' q : {q : (Spec (.of ℂ) ⟶ C.X) × ℂ //
  q.1 ≫ C.hom = Spec.map (CommRingCat.ofHom σ) ∧ w271602 q.1 t T ∧ w271602 q.1 s q.2}, ‖q.1.2‖ₑ ^ (2 / m : ℝ)

variable {C}

def w992691 (x : C.v294081) (t : C.field) : Prop := ∀ f, w593040 x.v903378 f ↔ ∃ a ∈ w461946 x.v903378, f = t * a

def w884518 (x : C.v294081) (T : Set C.X) (m : ℕ) (t s : C.field) (a : F) : Prop :=
  s • v440608 F m (D F _ t) ∈ C.w112251 T m ∧ w593040 x.v903378 (s - algebraMap F _ a) ∧ a ≠ 0

def w043323 [NumberField F] (x : C.v294081) (T : Set C.X) (m : ℕ) (h : ℝ) : Prop := ∀ (t : C.field)
  (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field) (a' : FinitePlace F → F),
  w992691 x t → (∀ v, w884518 x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → C.v296260 σ m (s v) t ≤ 1) →
  (∀ v, w884518 x T m t (s' v) (a' v) ∧ w931088 (s' v • v440608 F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def v624124 {E : Type} [Field E] [Algebra F E] {C' : w285463 E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))

def w944474 (g n r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (C' : w285463 E) (p : C'.X ⟶ P.C.X) (x' : C'.v294081) S,
  finrank ℚ F ≤ r → P.C.w236986 = g → P.Δ.card = n → P.v838020 = n → v624124 p → p x'.v903378 = P.x.v903378 →
  P.w392824 S → ∀ m : ℕ, 0 < m → w043323 x' (p ⁻¹' P.Δ) m (m * finrank F E * bound S a b B)

def w312011 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (m : ℕ),
  (∀ x : C.v294081, ∃ t, w992691 x t ∧ Transcendental F t) ∧ ∀ t : C.field, Transcendental F t →
    (Function.Bijective fun s : C.field => s • v440608 F m (D F _ t)) ∧ ∀ (σ : F →+* ℂ) (s s' t' : C.field), 0 < m →
      s • v440608 F m (D F _ t) = s' • v440608 F m (D F _ t') → C.v296260 σ m s t = C.v296260 σ m s' t'

def w125935 : Prop := ∀ (F E : Type) [Field F] [PerfectField F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
  (C : w285463 F), (∃ (C' : w285463 E) (p : C'.X ⟶ C.X), v624124 p) ∧ ∀ (C' : w285463 E)
    (p : C'.X ⟶ C.X), v624124 p → C'.w236986 = C.w236986 ∧ ∃ e : C.v294081 → C'.v294081,
      (∀ x, p ⁻¹' {x.v903378} = {(e x).v903378}) ∧ ∀ x j, w877088 x j → ∃ j', w877088 (e x) j' ∧
        w801563 j' = v973109 (w801563 j) E ∧ ∀ y χ χ', w078688 j y χ → (w078688 j' (e y) χ' ↔
          ∀ (c : w801563 j) (c' : w801563 j'), c'.1 = c.1.map (algebraMap F E) → χ' c' = algebraMap F E (χ c))

def w405962 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (x : C.v294081) j (n m : ℕ)
  (y : Fin n → C.v294081) (χ : Fin n → w801563 j →ₐ[F] F) (h : ℝ), w877088 x j → 0 < m →
  (∀ i, w078688 j (y i) (χ i)) → (w043323 x (.range fun i => (y i).v903378) m h ↔ w375980 m χ h)

def w219840 : Prop := ∀ (g r : ℕ) (a b B : ℝ), (w944474 g 0 r a b B ↔ w685212 g r a b B) ∧
  ∀ n, w944474 g n r (1 + a) (1 + a) B ↔ w036227 g n r a B

end w439130.w285463
