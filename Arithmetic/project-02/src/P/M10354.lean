import P.M66940
import P.M55303
import P.M35364

noncomputable section
namespace w439130.w285463.w733139
open w705092 CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField
open v861911 w919280 w285463.v296206
open w541206 (w371391 v804745)
open w738162 (w060579 w209100 w225677)
open LaurentSeries (derivative)
open scoped LaurentSeries

def v279246 {K L : Type} [Field K] [Field L] [Algebra K L] {D k : ℕ} (y z : L) (q : Fin D × Fin k → K) : L :=
  ∑ i, algebraMap K L (q i) * (y ^ (i.1 : ℕ) * z ^ (i.2 : ℕ))

def w451553 (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (D k : ℕ) (y z u : L) : Prop :=
  ∃ p q : Fin D × Fin k → K, (p ≠ 0 ∨ q ≠ 0) ∧ u * v279246 y z q = v279246 y z p

def w009020 (K : Type) {L : Type} [Field K] [Field L] [Algebra K L] (u : L) (n : ℕ) : Prop :=
  Transcendental K u ∧ FiniteDimensional K⟮u⟯ L ∧ finrank K⟮u⟯ L ≤ n

def v599322 : Prop := ∀ k n : ℕ, ∃ D, ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (y z u : L),
  w009020 K y k → w009020 K z n → w009020 K u n → w451553 K D k y z u

def w999707 : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (j : L →ₐ[K] K⸨X⸩) (k : ℕ) (y z : L), 0 < k →
  w371391 k (j y) → w371391 (k + 1) (j z) → (∀ f ∈ Algebra.adjoin K {y, z}, (j f).order ≤ 0) → K⟮y, z⟯ = ⊤ →
    w009020 K y k ∧ w009020 K z (k + 1)

def w441328 : Prop := ∀ (F K F' K' : Type) [Field F] [Field K] [Field F'] [Field K'] [Algebra F K] [Algebra F' K']
  (σ : F →+* F') (ψ : K →+* K') (u : K) (n : ℕ), ψ.comp (algebraMap F K) = (algebraMap F' K').comp σ →
  adjoin F' (Set.range ψ) = ⊤ → Algebra.Transcendental F' K' → w009020 F u n → w009020 F' (ψ u) n

def v389074 : Prop := ∀ (F K E : Type) [Field F] [Field K] [Field E] [Algebra F K] (σ : F →+* E) (Θ : K →+* E⸨X⸩)
  (τ u d : K), Θ.comp (algebraMap F K) = (algebraMap E E⸨X⸩).comp σ → D F K u = d • D F K τ →
    derivative E (Θ u) = Θ d * derivative E (Θ τ)

def w626528 (B : Subalgebra ℂ ℂ⸨X⸩) (ev : ℂ → B →ₐ[ℂ] ℂ) : Prop := (∀ f, v804745 {a | ‖a‖ ≤ 1} f → f ∈ B) ∧
  (∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B) ∧ ∀ f : B,
    (∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasSum (fun n : ℤ => f.1.coeff n * s ^ n) (ev s f)) ∧
    (∃ f' : B, f'.1 = LaurentSeries.derivative ℂ f.1 ∧ ∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, HasDerivAt (ev · f) (ev s f') s) ∧
    (f ≠ 0 → {s ∈ Metric.ball (0 : ℂ) 1 \ {0} | ev s f = 0}.Countable) ∧ ((∀ n < 0, f.1.coeff n = 0) →
      DifferentiableOn ℂ (Function.update (ev · f) 0 (f.1.coeff 0)) (Metric.ball 0 1))

theorem w023814 (h : w225677) : ∃ B ev, w626528 B ev := h

def w653299 (k : ℕ) (y : ℂ⸨X⸩) : Prop := w371391 k y ∧ v804745 {a | ‖a‖ ≤ 1} y

def w337187 (B : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (η : ℂ⸨X⸩) : Prop := (∀ n < 0, η.coeff n = 0) ∧ ∃ (y : ℂ⸨X⸩) (n e : ℕ)
  (a : Fin n → ℂ), w653299 k y ∧ (∀ i, ‖a i‖ ≤ 1) ∧ (∏ i, (y - algebraMap ℂ _ (a i))) ^ e * η ∈ B

def v899157 : Prop := ∀ (ι : Type) [Fintype ι] (w : ι → ℕ) (M : ℕ) (Λ ρ : ℝ), Function.Injective w → 0 < ρ →
  ∃ r₀ > (0 : ℝ), ∀ Q : Finset (ι → ℂ), Q.card ≤ M → ∃ r ∈ Set.Icc r₀ ρ, ∀ q ∈ Q, q ≠ 0 →
    ∃ i, q i ≠ 0 ∧ ∀ j ≠ i, Λ * (‖q j‖ / r ^ w j) ≤ ‖q i‖ / r ^ w i

def w000001 : Prop := ∀ k D M : ℕ, 0 < k → ∃ c : ℝ, ∀ B ev (y z : ℂ⸨X⸩) (Q : Finset (Fin D × Fin k → ℂ)),
  w626528 B ev → w653299 k y → w653299 (k + 1) z → Q.card ≤ M → ∃ r ∈ Set.Ioo (0 : ℝ) (1 / 50), ∀ q ∈ Q, q ≠ 0 →
    ∀ a a' : B, a.1 = v279246 y z q → a'.1 = derivative ℂ a.1 → ∀ s : ℂ, ‖s‖ = r →
      ev s a ≠ 0 ∧ ‖ev s a'‖ ≤ c * ‖ev s a‖

def v421866 : Prop := ∀ (k D M m N : ℕ), 0 < k → ∃ c ≥ (1 : ℝ), ∀ B ev (y z η : ℂ⸨X⸩) (L : Type) [Field L] [Countable L]
  (Θ : L →+* ℂ⸨X⸩) (Z : Finset (ℂ⸨X⸩ × L)), w626528 B ev → w653299 k y → w653299 (k + 1) z →
  (∀ f, Θ f ∈ ℂ⟮y, z⟯) → w337187 B k η → Z.card ≤ M →
  (∀ x ∈ Z, x.1 ≠ 0 ∧ w451553 ℂ D k y z x.1 ∧ η = Θ x.2 * (derivative ℂ x.1 / x.1) ^ m) →
  (∀ χ : L →+* ℂ, (∀ f a, Θ f = algebraMap ℂ _ a → χ f = a) → ∃ x ∈ Z, ‖χ x.2‖ ≤ N) → ‖η.coeff 0‖ ≤ c

section
variable {F K : Type} [Field F] [Field K] [Algebra F K]

variable (F) in
def w627267 (τ : K) (M : ℕ) (z : K × K) : Prop := D F K z.1 = z.2 • D F K τ ∧ z.2 ≠ 0 ∧ finrank F⟮z.1⟯ K ≤ M

def w021741 (σ : F →+* ℂ) (m M N : ℕ) (s τ : K) : Prop := ∃ Z : Finset (K × K), Z.card ≤ M ∧ (∀ z ∈ Z, w627267 F τ M z) ∧
  ∀ χ : v106995 K σ, ∃ z ∈ Z, ‖χ.1 (s * (z.1 / z.2) ^ m)‖ ≤ N

end

def w472527 : Prop := ∀ k m M N : ℕ, 0 < k → ∃ c ≥ (1 : ℝ), w403514 fun F K _ _ _ _ => ∀ B ev (σ : F →+* ℂ)
  (Θ : K →+* ℂ⸨X⸩) (y z : ℂ⸨X⸩) (s τ : K), w626528 B ev → Θ.comp (algebraMap F K) = (algebraMap ℂ _).comp σ →
  w653299 k y → w653299 (k + 1) z → (∀ f ∈ Algebra.adjoin ℂ {y, z}, f.order ≤ 0) → adjoin ℂ (Set.range Θ) = ℂ⟮y, z⟯ →
  Transcendental F τ → w337187 B k (Θ s * derivative ℂ (Θ τ) ^ m) → w021741 σ m M N s τ →
    ‖(Θ s * derivative ℂ (Θ τ) ^ m).coeff 0‖ ≤ c

def w871206 : Prop := ∀ g m M N : ℕ, 0 < g → ∃ c ≥ (1 : ℝ), w403514 fun F K _ _ _ _ => ∀ (E : Type) [Field E]
  [Algebra F E] (j : K →ₐ[F] F⸨X⸩) (n : ℕ) (χ : Fin n → w801563 j →ₐ[F] F) (σ : E →+* ℂ) (ι : w801563 j →ₐ[F] E⸨X⸩)
  (μ : E) (s τ : K), (j τ).order = 1 → w060579 g (w801563 j) → w405005 g χ (InfinitePlace.mk σ).1 ι μ →
  w939771 m χ (j s * derivative F (j τ) ^ m) → w021741 (σ.comp (algebraMap F E)) m M N s τ →
    ‖σ (μ ^ m * algebraMap F E ((j s * derivative F (j τ) ^ m).coeff 0))‖ ≤ c

def w756353 : Prop := ∀ m M N : ℕ, ∃ c ≥ (1 : ℝ), w403514 fun F K _ _ _ _ => ∀ (σ : F →+* ℂ) (T s : K) (n e : ℕ)
  (β : Fin n → F) (p : Polynomial F) (R : ℝ), Transcendental F T → F⟮T⟯ = ⊤ → 0 < R → (∀ j, ‖σ (β j)‖ ≤ R) →
  s * (∏ j, (1 - algebraMap F K (β j) * T)) ^ e = Polynomial.aeval T p → w021741 σ m M N s T →
    ‖σ (p.coeff 0)‖ ≤ c * R ^ m

def w455170 {F : Type} [Field F] [NumberField F] {C : w285463 F} (x : C.v294081) (T : Set C.X) (m M N : ℕ) (h : ℝ) :
    Prop := ∀ (t : C.field) (s : InfinitePlace F → C.field) (a : InfinitePlace F → F) (s' : FinitePlace F → C.field)
  (a' : FinitePlace F → F), w992691 x t →
  (∀ v, w884518 x T m t (s v) (a v) ∧ ∀ σ, InfinitePlace.mk σ = v → w021741 σ m M N (s v) t) →
  (∀ v, w884518 x T m t (s' v) (a' v) ∧ w931088 (s' v • v440608 F m (D F _ t)) v.1) →
  {v : FinitePlace F | v (a' v) ≠ 1}.Finite →
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤ h

def w685381 (g n : ℕ) : Prop := ∀ m M N : ℕ, 0 < m → ∃ c : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] (P : Pair F) (σ : P.v265048 E n) (h : ℝ), P.C.w236986 = g → P.w850296 h →
    w455170 σ.x (σ.p ⁻¹' P.Δ) m M N (finrank ℚ E * (m * h + c))

def w666698 : Prop := ∀ g n, 0 < g → w685381 g n

def w518180 : Prop := ∀ n, 2 ≤ n → w685381 0 n

def w861003 {E : Type} [Field E] {C : w285463 E} (x : C.v294081) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field)), w992691 x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, w884518 x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, w627267 E τ M z) ∧
    ∀ β : ℕ+ → Set E, w862952 β → ∃ y ∈ Y, (∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * y.2 ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, w862952 β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, y.1 * (z.1 / z.2) ^ m ∈ β' N

def w352120 : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : w285463 E) (x : C.v294081) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (h : ℝ), a ≠ 0 → b ≠ 0 →
  w861003 x T a b m k M N → w455170 x T m M N h → m * (logHeight a - logHeight b) ≤ k * h + c * finrank ℚ E

def w201080 : Prop := ∀ (Φ : w945100) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k : ℕ),
  w440953 Φ.π Φ.v222264 → v381033 Φ.v222264 s r k → ∃ m > 0, ∃ (M : ℕ) (N : ℕ+), ∀ (E : Type) [Field E] [NumberField E]
    (φ : Φ.w233111 E) (x : φ.C.v294081) a b, φ.i x.v903378 ∉ Set.range Φ.z → v720516 (x.1 ≫ φ.i) s a →
      v720516 (x.1 ≫ φ.i) r b → w861003 x (φ.i ⁻¹' Set.range Φ.z) a b m k M N

def w365633 : Prop := w997902 → v599322
def w202461 : Prop := v899157 → w000001
def w315469 : Prop := w000001 → v421866
def w776843 : Prop := w997902 → v599322 → w999707 → w441328 → v389074 → v421866 → w472527
def w247410 : Prop := w997902 → w209100 → w225677 → w494574.v383891.v462320 → w472527 → w871206
def w875733 : Prop := w997902 → w225677 → w472527 → w756353

theorem w234255 (w150829 : w666698) (lines : w518180) (bound : w352120) (cells : w201080) :
    w871506 := by
  intro g n hyp Φ ν ν' s r k w649625 hk w063158
  obtain ⟨m, hm, M, N, hc⟩ := cells Φ ν ν' s r k w649625 w063158
  obtain ⟨c, hb⟩ := bound m k M N hm
  obtain ⟨c', ht⟩ : ∃ c' : ℝ, _ := (g.eq_zero_or_pos.elim (fun e => e ▸ lines n (by omega)) (w150829 g n) : w685381 g n)
    m M N hm
  refine ⟨(c' + c / k) / m, ?_⟩
  rintro F _ _ P w gen ⟨E, _, _, _, σ, t, i, a, b, hi, hz, ha, hb', rfl⟩ h hh
  have key := hb E σ.C σ.x _ ν ν' a b _ ha.1 hb'.1
    (hc E ⟨σ.C, t, i, hi⟩ σ.x a b (fun h => P.off (σ.point ▸ hz.le h)) ha hb') (by
      have := ht F E P σ h gen hh
      rwa [← hz] at this)
  have pos : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left (key.trans_eq ?_) hm'
  field_simp
  ring

end w439130.w285463.w733139
