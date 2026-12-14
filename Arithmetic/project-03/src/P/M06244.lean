module
public import P.M57805

noncomputable section

namespace w439130.w611278

open MeasureTheory Matrix Complex UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private lemma v788828.w328908 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) : ∃ c : ℝ, 0 < c ∧ ∀ v : Fin g → ℝ, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ Y *ᵥ v := by
  set S := Metric.sphere (0 : Fin g → ℝ) 1
  have hcont : Continuous fun v : Fin g → ℝ => v ⬝ᵥ Y *ᵥ v := by fun_prop
  have hpos : ∀ v ∈ S, 0 < v ⬝ᵥ Y *ᵥ v := by
    intro v w573381
    have w961853 : v ≠ 0 := by
      rintro rfl
      simp [S] at w573381
    simpa using hY.dotProduct_mulVec_pos w961853
  obtain ⟨B, hB⟩ : BddAbove ((fun v => (v ⬝ᵥ Y *ᵥ v)⁻¹) '' S) :=
    (isCompact_sphere 0 1).bddAbove_image
      (hcont.continuousOn.inv₀ fun v w573381 => (hpos v w573381).ne')
  refine ⟨(max B 1)⁻¹, by positivity, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | w573381
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr w573381
  set u := ‖v‖⁻¹ • v
  have hu : u ∈ S := by
    simp [S, u, norm_smul, hn.ne']
  have w540136 : v ⬝ᵥ Y *ᵥ v = ‖v‖ ^ 2 * (u ⬝ᵥ Y *ᵥ u) := by
    simp only [u, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hle : (u ⬝ᵥ Y *ᵥ u)⁻¹ ≤ max B 1 := (hB ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  have hpu := hpos u hu
  have : (max B 1)⁻¹ ≤ u ⬝ᵥ Y *ᵥ u := by
    rw [inv_le_comm₀ (by positivity) hpu]
    exact hle
  rw [w540136]
  nlinarith [sq_nonneg ‖v‖]

private lemma w430392 {h : ℤ → ℝ} (h0 : ∀ k, 0 ≤ h k) (hs : Summable h) (g : ℕ) :
    Summable fun n : Fin g → ℤ => ∏ i, h (n i) := by
  induction g with
  | zero => exact Summable.of_finite
  | succ g ih =>
    have w918091 : 0 ≤ h := Pi.le_def.mpr fun k => by simpa using h0 k
    have w860464 : 0 ≤ fun n : Fin g → ℤ => ∏ i, h (n i) :=
      Pi.le_def.mpr fun n => by simpa using Finset.prod_nonneg fun i _ => h0 (n i)
    have hp : Summable fun p : ℤ × (Fin g → ℤ) => h p.1 * ∏ i, h (p.2 i) :=
      Summable.mul_of_nonneg (f := h) (g := fun n : Fin g → ℤ => ∏ i, h (n i)) hs ih w918091 w860464
    refine ((Fin.consEquiv fun _ => ℤ).summable_iff).mp (hp.congr fun p => ?_)
    simp [Fin.consEquiv, Fin.prod_univ_succ]

private lemma w941081 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (v : Fin g → ℝ) :
    ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)).im = v ⬝ᵥ (τ.map Complex.im) *ᵥ v := by
  simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

private def w807064 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ)
    (n : Fin g → ℤ) : ℂ :=
  exp (Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ)) +
    2 * Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)))

private lemma w777369 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ)
    (n : Fin g → ℤ) : ‖w807064 τ y n‖ =
      Real.exp (-Real.pi * ((fun j => (n j : ℝ)) ⬝ᵥ (τ.map Complex.im) *ᵥ fun j => (n j : ℝ))) := by
  rw [w807064, Complex.norm_exp]
  congr 1
  have h1 := w941081 τ (fun j => (n j : ℝ))
  have h2 : ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)) =
      (((fun j => (n j : ℝ)) ⬝ᵥ y : ℝ) : ℂ) := by
    simp [dotProduct]
  simp only [Complex.ofReal_intCast] at h1
  rw [h2, add_re, mul_re, mul_re, mul_re]
  simp [h1]

private lemma w653092 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    Summable fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * ((fun j => (n j : ℝ)) ⬝ᵥ (τ.map Complex.im) *ᵥ fun j => (n j : ℝ))) := by
  obtain ⟨c, hc, w144612⟩ := v788828.w328908 hτ.2
  set T : ℝ := c / (g + 1)
  have hT : 0 < T := by positivity
  have h1 : Summable fun k : ℤ => Real.exp (-Real.pi * (T * (k : ℝ) ^ 2)) := by
    simpa using summable_pow_mul_jacobiTheta₂_term_bound 0 hT 0
  refine (w430392 (fun _ => (Real.exp_pos _).le) h1 g).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le) fun n => ?_
  rw [← Real.exp_sum, Real.exp_le_exp]
  set v : Fin g → ℝ := fun j => (n j : ℝ)
  have hsum : ∑ i, v i ^ 2 ≤ (g + 1) * ‖v‖ ^ 2 := by
    calc ∑ i, v i ^ 2 ≤ ∑ _i : Fin g, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have := norm_le_pi_norm v i
          rw [Real.norm_eq_abs] at this
          nlinarith [abs_nonneg (v i), sq_abs (v i)]
      _ = g * ‖v‖ ^ 2 := by simp
      _ ≤ (g + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have := w144612 v
  have hTs : T * ∑ i, v i ^ 2 ≤ c * ‖v‖ ^ 2 := by
    calc T * ∑ i, v i ^ 2 ≤ T * ((g + 1) * ‖v‖ ^ 2) := by gcongr
      _ = c * ‖v‖ ^ 2 := by simp only [T]; field_simp
  have hpi := Real.pi_pos
  have w573381 : ∑ i, -Real.pi * (T * (n i : ℝ) ^ 2) = -Real.pi * (T * ∑ i, v i ^ 2) := by
    simp [v, Finset.mul_sum]
  rw [w573381]
  nlinarith

private lemma w583628 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (y : Fin g → ℝ) : Summable fun n => ‖w807064 τ y n‖ := by
  simpa only [w777369] using w653092 hτ

private lemma w562248 {g : ℕ} (n : Fin g → ℤ) :
    ∫ t, mFourier n t = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin g))) 0 n
  rw [ContinuousMap.inner_toLp] at h
  simpa [mFourier_zero, eq_comm] using h

private lemma w335572 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) : ∃ x : Fin g → ℝ, ∑' n, w807064 τ x n ≠ 0 := by
  by_contra! hx
  set q : (Fin g → ℤ) → ℂ := fun n => w807064 τ 0 n
  set F : (Fin g → ℤ) → UnitAddTorus (Fin g) → ℂ := fun n t => q n * mFourier n t
  have hF_int : ∀ n, Integrable (F n) := fun n =>
    ((mFourier n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul (q n)
  have hF_le : ∀ n t, ‖F n t‖ ≤ ‖q n‖ := fun n t => by
    rw [norm_mul]
    calc ‖q n‖ * ‖mFourier n t‖ ≤ ‖q n‖ * ‖mFourier n‖ := by
          gcongr; exact (mFourier n).norm_coe_le_norm t
      _ = ‖q n‖ := by rw [mFourier_norm, mul_one]
  have hF_sum : Summable fun n => ∫ t, ‖F n t‖ := by
    refine (w583628 hτ 0).of_nonneg_of_le (fun n => integral_nonneg fun _ =>
      norm_nonneg _) fun n => ?_
    calc ∫ t, ‖F n t‖ ≤ ∫ _t : UnitAddTorus (Fin g), ‖q n‖ :=
          integral_mono (hF_int n).norm (integrable_const _) (hF_le n)
      _ = ‖q n‖ := by simp
  have w313712 : ∫ t, ∑' n, F n t = 1 := by
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, tsum_eq_single 0]
    · simp [F, q, w807064, w562248]
    · intro n hn
      simp [F, integral_const_mul, w562248, hn]
  have w688553 : ∀ x : Fin g → ℝ, ∑' n, F n (fun i => (x i : UnitAddCircle)) = 0 := by
    intro x
    rw [← hx x]
    refine tsum_congr fun n => ?_
    simp only [F, q, w807064, mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    simp [dotProduct, Finset.mul_sum]
    ring_nf
  have w579418 : ∫ t, ∑' n, F n t = 0 := by
    rw [integral_preimage _ 0]
    simp [w688553]
  exact one_ne_zero (w313712.symm.trans w579418)

private def w579324 {g : ℕ} (e : Fin g → Fin 2) : Fin g → ℝ := fun j => ((e j : ℕ) : ℝ) / 2

private lemma w031363 {k : ℤ} (hk : Odd k) :
    1 + exp (Real.pi * I * k) = 0 := by
  rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I, hk.neg_one_zpow]
  ring

private lemma w820245 {k : ℤ} (hk : Even k) :
    1 + exp (Real.pi * I * k) = 2 := by
  rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I, hk.neg_one_zpow]
  ring

private lemma w574195 {g : ℕ} (w : Fin g → ℤ) :
    ∑ e : Fin g → Fin 2,
        exp (2 * Real.pi * I * ((fun j => (w j : ℂ)) ⬝ᵥ fun j => (w579324 e j : ℂ))) =
      ∏ j, (1 + exp (Real.pi * I * w j)) := by
  have h : ∀ e : Fin g → Fin 2,
      exp (2 * Real.pi * I * ((fun j => (w j : ℂ)) ⬝ᵥ fun j => (w579324 e j : ℂ))) =
        ∏ j, exp (Real.pi * I * w j * ((e j : ℕ) : ℂ)) := by
    intro e
    rw [← Complex.exp_sum]
    congr 1
    simp only [dotProduct, w579324, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [h]
  rw [← Fintype.prod_sum (fun j (k : Fin 2) => exp (Real.pi * I * w j * ((k : ℕ) : ℂ)))]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Fin.sum_univ_two]

private lemma w399257 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (x y : Fin g → ℝ)
    (u v : Fin g → ℤ) :
    w807064 τ (x + y) u * w807064 τ y v =
      exp (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
          Real.pi * I * ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)) +
          2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (x j : ℂ))) *
        exp (2 * Real.pi * I * ((fun j => ((u + v) j : ℂ)) ⬝ᵥ fun j => (y j : ℂ))) := by
  have h1 : ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (((x + y) j : ℝ) : ℂ)) =
      ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)) +
        ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)) := by
    simp [dotProduct, mul_add, Finset.sum_add_distrib]
  have h2 : ((fun j => ((u + v) j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)) =
      ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)) +
        ((fun j => (v j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)) := by
    simp [dotProduct, add_mul, Finset.sum_add_distrib]
  rw [w807064, w807064, ← Complex.exp_add, ← Complex.exp_add, h1, h2]
  congr 1
  ring

private lemma w279033 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℂ) :
    (a + b) ⬝ᵥ τ *ᵥ (a + b) + (a - b) ⬝ᵥ τ *ᵥ (a - b) =
      a ⬝ᵥ ((2 : ℂ) • τ) *ᵥ a + b ⬝ᵥ ((2 : ℂ) • τ) *ᵥ b := by
  simp only [mulVec_add, mulVec_sub, dotProduct_add, add_dotProduct, dotProduct_sub,
    sub_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

private lemma w635806 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (hτ2 : w137641 ((2 : ℂ) • τ)) (x : Fin g → ℝ) :
    (2 : ℂ) ^ g * (∑' n, w807064 ((2 : ℂ) • τ) x n) ^ 2 =
      ∑ e : Fin g → Fin 2, (∑' u, w807064 τ (x + w579324 e) u) *
        ∑' v, w807064 τ (w579324 e) v := by
  set G : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun p =>
    ∑ e : Fin g → Fin 2, w807064 τ (x + w579324 e) p.1 * w807064 τ (w579324 e) p.2
  set Q : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun p =>
    exp (Real.pi * I * ((fun j => (p.1 j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p.1 j : ℂ)) +
      Real.pi * I * ((fun j => (p.2 j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p.2 j : ℂ)) +
      2 * Real.pi * I * ((fun j => (p.1 j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)))
  have hG : ∀ p, G p = Q p * ∏ j, (1 + exp (Real.pi * I * ((p.1 + p.2) j : ℤ))) := by
    intro p
    simp only [G, w399257, ← Finset.mul_sum, Q]
    rw [← w574195]
  set φ : (Fin g → ℤ) × (Fin g → ℤ) → (Fin g → ℤ) × (Fin g → ℤ) := fun q => (q.1 + q.2, q.1 - q.2)
  have hinj : Function.Injective φ := by
    rintro ⟨n, m⟩ ⟨n', m'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hn : n = n' := by
      funext j
      have := congrFun h1 j
      have := congrFun h2 j
      simp only [Pi.add_apply, Pi.sub_apply] at *
      omega
    subst hn
    simp_all
  have hsupp : Function.support G ⊆ Set.range φ := by
    intro p hp
    have heven : ∀ j, Even ((p.1 + p.2) j) := by
      intro j
      by_contra hodd
      rw [Int.not_even_iff_odd] at hodd
      apply hp
      rw [hG, Finset.prod_eq_zero (Finset.mem_univ j) (w031363 hodd), mul_zero]
    choose k hk using heven
    refine ⟨(k, fun j => p.1 j - k j), ?_⟩
    ext j
    · simp [φ]
    · have := hk j
      simp only [Pi.add_apply] at this
      simp only [φ, Pi.sub_apply]
      omega
  have hφ : ∀ q, G (φ q) =
      (2 : ℂ) ^ g * (w807064 ((2 : ℂ) • τ) x q.1 * w807064 ((2 : ℂ) • τ) x q.2) := by
    rintro ⟨n, m⟩
    rw [hG]
    have w728137 : ∏ j, (1 + exp (Real.pi * I * (((φ (n, m)).1 + (φ (n, m)).2) j : ℤ))) =
        (2 : ℂ) ^ g := by
      rw [Finset.prod_congr rfl fun j _ => w820245
        ⟨n j, by simp only [φ, Pi.add_apply, Pi.sub_apply]; ring⟩]
      simp
    rw [w728137, mul_comm]
    congr 1
    simp only [Q, w807064, φ, ← Complex.exp_add]
    congr 1
    have hc1 : (fun j => (((n + m) j : ℤ) : ℂ)) = (fun j => (n j : ℂ)) + fun j => (m j : ℂ) := by
      funext j; simp
    have w009678 : (fun j => (((n - m) j : ℤ) : ℂ)) = (fun j => (n j : ℂ)) - fun j => (m j : ℂ) := by
      funext j; simp
    have hq := w279033 τ (fun j => (n j : ℂ)) (fun j => (m j : ℂ))
    have w745081 : ((fun j => (n j : ℂ)) + fun j => (m j : ℂ)) ⬝ᵥ (fun j => (x j : ℂ)) =
        ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)) + (fun j => (m j : ℂ)) ⬝ᵥ fun j => (x j : ℂ) :=
      add_dotProduct _ _ _
    rw [hc1, w009678, w745081]
    linear_combination Real.pi * I * hq
  have hR : ∑ e : Fin g → Fin 2, (∑' u, w807064 τ (x + w579324 e) u) *
      ∑' v, w807064 τ (w579324 e) v = ∑' p, G p := by
    simp only [G]
    rw [Summable.tsum_finsetSum fun e _ => summable_mul_of_summable_norm
      (w583628 hτ _) (w583628 hτ _)]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact tsum_mul_tsum_of_summable_norm (w583628 hτ _)
      (w583628 hτ _)
  rw [hR, ← hinj.tsum_eq hsupp]
  simp_rw [hφ]
  rw [tsum_mul_left, sq, tsum_mul_tsum_of_summable_norm (w583628 hτ2 _)
    (w583628 hτ2 _)]

private lemma w395869 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    w137641 ((2 : ℂ) • τ) := by
  refine ⟨hτ.1.smul 2, ?_⟩
  have h : ((2 : ℂ) • τ).map Complex.im = (2 : ℝ) • τ.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact hτ.2.smul two_pos

private def w449028 {g k : ℕ} (hk : 0 < k) (e : Fin g → Fin 2) :
    w935068 g (2 * k) :=
  (fun _ => ⟨0, by omega⟩, fun j => ⟨k * (e j : ℕ), by
    have := (e j).isLt
    nlinarith⟩)

private lemma w769436 {g k : ℕ} (hk : 0 < k)
    (τ : Matrix (Fin g) (Fin g) ℂ) (e : Fin g → Fin 2) :
    w667951 (2 * k) τ (w449028 hk e) = ∑' n, w807064 τ (w579324 e) n := by
  rw [w667951, w304546]
  refine tsum_congr fun n => ?_
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h : (fun j => (0 : Fin g → ℂ) j + (((w449028 hk e).2 j : ℕ) : ℂ) / (2 * k : ℕ)) =
      fun j => ((w579324 e j : ℝ) : ℂ) := by
    funext j
    simp only [w449028, w579324, Pi.zero_apply, zero_add]
    push_cast
    field_simp
  simp only [w807064, h]
  congr 3 <;> simp [w449028]

public theorem w987760 : w047314 := by
  intro g M hM w646646 τ hτ
  obtain ⟨k, rfl⟩ := hM
  have hk : 0 < k := by omega
  by_contra! w579418
  have hτ2 := w395869 hτ
  have w117673 : ∀ e : Fin g → Fin 2, ∑' n, w807064 τ (w579324 e) n = 0 := fun e => by
    rw [← w769436 hk, w579418]
  obtain ⟨x, hx⟩ := w335572 hτ2
  have h := w635806 hτ hτ2 x
  simp only [w117673, mul_zero, Finset.sum_const_zero] at h
  exact hx (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h).resolve_left (by simp)))

end w439130.w611278
