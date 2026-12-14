import P.M58238

noncomputable section

namespace w439130.w285463.v861911



section

open NumberField AlgebraicGeometry w439130.w285463 Module MeasureTheory
open scoped ENNReal

theorem w947463 (w165243 : w229091) {E : Type} [Field E] (C : w285463 E) (z : C.X) (c : E)
    {f : C.field} (h : w593040 z f) : w593040 z (algebraMap E C.field c * f) := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb⟩ := RingHom.mem_range.mp ((w165243 E C).2.1 c z)
  exact ⟨b * a, Ideal.mul_mem_left _ _ ha, by rw [map_mul, hb]⟩

theorem w174363 (w165243 : w229091) {E : Type} [Field E] {C : w285463 E} {x : C.v294081}
    {T : Set C.X} {m : ℕ} {t s : C.field} {a c : E} (h : w884518 x T m t s a) (hc : c ≠ 0) :
    w884518 x T m t (algebraMap E C.field c * s) (c * a) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, mul_ne_zero hc h3⟩
  · rw [mul_smul, algebraMap_smul]
    exact Submodule.smul_mem _ c h1
  · have := w947463 w165243 C x.v903378 c h2
    convert this using 1
    rw [map_mul, mul_sub]

theorem w131148 {E K : Type} [Field E] [Field K] [Algebra E K] (σ : E →+* ℂ) (m : ℕ)
    (c : E) (s t : K) :
    w588337 σ m (algebraMap E K c * s) t = ‖σ c‖ₑ ^ (2 / m : ℝ) * w588337 σ m s t := by
  unfold w588337
  have hc : ‖σ c‖ₑ ^ (2 / m : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) enorm_ne_top
  rw [← lintegral_const_mul' _ _ hc]
  congr 1
  ext T
  rw [← ENNReal.tsum_mul_left]
  congr 1
  ext χ
  have e : χ.1.1 (algebraMap E K c) = σ c := RingHom.congr_fun χ.1.2 c
  rw [map_mul, e, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

theorem w797477 (A : ℝ) (m : ℕ) (hm : 0 < m) (hA : 1 ≤ A) :
    ‖((((⌈A⌉₊ ^ m : ℕ) : ℂ))⁻¹)‖ₑ ^ (2 / m : ℝ) * ENNReal.ofReal A ≤ 1 ∧
      Real.log ((⌈A⌉₊ ^ m : ℕ) : ℝ) ≤ m * Real.log (2 * A) := by
  have hK : (1 : ℝ) ≤ ⌈A⌉₊ := hA.trans (Nat.le_ceil A)
  have hK2 : (⌈A⌉₊ : ℝ) ≤ 2 * A := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hA)
    linarith
  constructor
  · rw [← ofReal_norm, norm_inv, Complex.norm_natCast,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_one.mpr
    rw [Real.inv_rpow (by positivity), Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have : (m : ℝ) * (2 / m) = 2 := by field_simp
    rw [this, inv_mul_le_iff₀ (by positivity), mul_one, Real.rpow_two]
    nlinarith [Nat.le_ceil A]
  · rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hK2) (Nat.cast_nonneg m)

theorem w092977 {E : Type} [Field E] [NumberField E] (N : ℕ) (hN : 0 < N) :
    ∑ᶠ v : FinitePlace E, Real.log (v (N : E)) = -(finrank ℚ E * Real.log N) := by
  have h0 : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← Real.log_finprod (fun v => FinitePlace.pos_iff.mpr h0),
    FinitePlace.prod_eq_inv_abs_norm h0]
  have : (N : E) = algebraMap ℚ E (N : ℚ) := (map_natCast _ N).symm
  rw [this, Algebra.norm_algebraMap]
  push_cast
  rw [Real.log_inv, abs_of_nonneg (by positivity), Real.log_pow]

theorem w787280 (g : w037467) (w165243 : w229091) : w816080 := by
  intro E _ _ C x T m N h τ s α s' α' A hm hN hcan w484628 hfin hinf w630504
  set k : InfinitePlace E → ℕ := fun v => ⌈A v⌉₊ ^ m
  have w999132 : ∀ v, k v ≠ 0 := fun v =>
    pow_ne_zero _ (Nat.ceil_pos.mpr (zero_lt_one.trans_le (hinf v).2.1)).ne'
  have w532320 : ∀ v, (k v : E) ≠ 0 := fun v => Nat.cast_ne_zero.mpr (w999132 v)
  have w595136 : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hα' : ∀ v, α' v ≠ 0 := fun v => (w630504 v).1.2.2
  have hα : ∀ v, α v ≠ 0 := fun v => (hinf v).1.2.2
  have hS : (⋃ a ∈ Set.range α', Function.mulSupport (fun v : FinitePlace E => v a)).Finite :=
    hfin.biUnion fun a ⟨w, hw⟩ => hw ▸ FinitePlace.hasFiniteMulSupport (hα' w)
  have w790653 : (Function.mulSupport (fun v : FinitePlace E => v (N : E))).Finite :=
    FinitePlace.hasFiniteMulSupport w595136
  have hsub : ∀ v : FinitePlace E, v (α' v) ≠ 1 →
      v ∈ ⋃ a ∈ Set.range α', Function.mulSupport (fun v : FinitePlace E => v a) :=
    fun v w573381 => Set.mem_biUnion ⟨v, rfl⟩ w573381
  have key := hcan τ (fun v => algebraMap E _ ((k v : E)⁻¹) * s v) (fun v => (k v : E)⁻¹ * α v)
    (fun v => algebraMap E _ (N : E) * s' v) (fun v => (N : E) * α' v) w484628 ?_ ?_ ?_
  rotate_left
  · intro v
    refine ⟨w174363 w165243 (hinf v).1 (inv_ne_zero (w532320 v)), fun σ hσ => ?_⟩
    rw [g.w144733, w131148, map_inv₀, map_natCast]
    calc _ ≤ ‖((k v : ℂ))⁻¹‖ₑ ^ (2 / m : ℝ) * ENNReal.ofReal (A v) :=
          by gcongr; exact (hinf v).2.2 σ hσ
      _ ≤ 1 := (w797477 (A v) m hm (hinf v).2.1).1
  · intro v
    refine ⟨w174363 w165243 (w630504 v).1 w595136, ?_⟩
    rw [map_natCast]
    exact (w630504 v).2
  · refine (w790653.union hS).subset fun v w573381 => ?_
    by_contra H
    rw [Set.mem_union, not_or] at H
    apply w573381
    have h1 : v (N : E) = 1 := by simpa [Function.mem_mulSupport] using H.1
    have h2 : v (α' v) = 1 := by
      by_contra H2
      exact H.2 (hsub v H2)
    simp only [map_mul, h1, h2, mul_one]
  have w624264 : ∀ v : InfinitePlace E, (v.mult : ℝ) * Real.log (v ((k v : E)⁻¹ * α v)) =
      v.mult * Real.log (v (α v)) - v.mult * Real.log (k v) := by
    intro v
    have w370123 : ((k v : ℝ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (w999132 v))
    rw [map_mul, map_inv₀, InfinitePlace.map_natCast,
      Real.log_mul w370123 ((map_ne_zero v).mpr (hα v)), Real.log_inv]
    ring
  have w959359 : ∑ᶠ v : FinitePlace E, Real.log (v ((N : E) * α' v)) =
      ∑ᶠ v : FinitePlace E, Real.log (v (N : E)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) := by
    rw [← finsum_add_distrib]
    · congr 1
      ext v
      rw [map_mul, Real.log_mul ((map_ne_zero v).mpr w595136) ((map_ne_zero v).mpr (hα' v))]
    · exact w790653.subset fun v w573381 h1 => w573381 (by beta_reduce at h1 ⊢; rw [h1, Real.log_one])
    · exact hS.subset fun v w573381 => hsub v fun h1 => w573381 (by beta_reduce; rw [h1, Real.log_one])
  rw [Finset.sum_congr rfl (fun v _ => w624264 v), Finset.sum_sub_distrib, w959359,
    w092977 N hN] at key
  have hsum : ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (k v) ≤
      ∑ v : InfinitePlace E, (m : ℝ) * (v.mult * Real.log (2 * A v)) :=
    Finset.sum_le_sum fun v _ => by
      have := mul_le_mul_of_nonneg_left (w797477 (A v) m hm (hinf v).2.1).2
        (Nat.cast_nonneg (α := ℝ) v.mult)
      calc _ ≤ _ := this
        _ = _ := by ring
  rw [Finset.mul_sum]
  linarith

end

theorem w422505 : w245073 := by
  exact fun g w165243 => w787280 g w165243

end w439130.w285463.v861911
