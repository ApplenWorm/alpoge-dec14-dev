module
public import P.M14780

@[expose] public section

namespace w387988

namespace w813411

open PowerSeries Filter Topology

theorem w697251 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (w186983 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [w186983, coeff_mk]

theorem w382761 (f : ℂ → ℂ) :
    constantCoeff (w186983 f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, w697251]
  simp

theorem w792534 {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    w186983 f = w186983 g := by
  ext n
  rw [w697251, w697251, h.iteratedDeriv_eq n]

theorem w173906 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    w186983 (fun s ↦ f s + g s) = w186983 f + w186983 g := by
  ext n
  rw [map_add, w697251, w697251, w697251,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem w808539 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    w186983 (fun s ↦ f s - g s) = w186983 f - w186983 g := by
  ext n
  rw [map_sub, w697251, w697251, w697251,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem w493340 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    w186983 (fun s ↦ f s * g s) = w186983 f * w186983 g := by
  ext n
  rw [w697251, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [w697251, w697251]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

theorem w416433 (c : ℂ) : w186983 (fun _ ↦ c) = C c := by
  ext n
  rw [w697251, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

theorem w342942 : w186983 (fun s ↦ s) = X := by
  ext n
  rw [w697251, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

theorem w871283 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : w186983 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [w697251, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← Complex.taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

def w854936 : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' ha hb := AnalyticAt.mul ha hb
  one_mem' := analyticAt_const
  add_mem' ha hb := AnalyticAt.add ha hb
  zero_mem' := analyticAt_const
  neg_mem' ha := AnalyticAt.neg ha

theorem w376676 (f : w854936) : AnalyticAt ℂ (f : ℂ → ℂ) 0 := f.2

noncomputable def w357211 : w854936 →+* LaurentSeries ℂ where
  toFun f := HahnSeries.ofPowerSeries ℤ ℂ (w186983 f)
  map_one' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (w186983 fun _ ↦ (1 : ℂ)) = 1
    rw [w416433, map_one, map_one]
  map_mul' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (w186983 fun s ↦ f.1 s * g.1 s) = _
    rw [w493340 f.2 g.2, map_mul]
  map_zero' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (w186983 fun _ ↦ (0 : ℂ)) = 0
    rw [w416433, map_zero, map_zero]
  map_add' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (w186983 fun s ↦ f.1 s + g.1 s) = _
    rw [w173906 f.2 g.2, map_add]

def w396698 (t : ℂ) : w854936 →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) t).comp w854936.subtype

theorem w669786 (t : ℂ) (f : w854936) : w396698 t f = (f : ℂ → ℂ) t := rfl

theorem w320689 {f g : w854936}
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), w396698 t f = w396698 t g) :
    w357211 f = w357211 g :=
  congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (w792534 h)

theorem w055220 {f : w854936} (h : w357211 f = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), w396698 t f = 0 := by
  have h' : w186983 (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h
  exact w871283 f.2 h'

theorem w384691 {f : w854936} (h : w396698 0 f ≠ 0) : w357211 f ≠ 0 := by
  intro h0
  have h' : w186983 (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h0
  apply h
  rw [w669786, ← w382761 (f : ℂ → ℂ), h', map_zero]

noncomputable def w606183 (f : w854936) (h : w396698 0 f ≠ 0) : w854936 :=
  ⟨fun t ↦ ((f : ℂ → ℂ) t)⁻¹, AnalyticAt.inv f.2 h⟩

theorem w233354 (f : w854936) (h : w396698 0 f ≠ 0) (t : ℂ) :
    w396698 t (w606183 f h) = (w396698 t f)⁻¹ := rfl

theorem w478698 (f : w854936) (h : w396698 0 f ≠ 0) :
    w357211 (w606183 f h) = (w357211 f)⁻¹ := by
  have hc : ∀ᶠ t in 𝓝 (0 : ℂ), w396698 t f ≠ 0 :=
    (w376676 f).continuousAt.eventually_ne h
  have h1 : w357211 (w606183 f h * f) = w357211 1 := w320689 (by
    filter_upwards [hc] with t ht
    rw [map_mul, w233354, map_one, inv_mul_cancel₀ ht])
  rw [map_mul, map_one] at h1
  exact eq_inv_of_mul_eq_one_left h1

def w094837 : w854936 := ⟨fun t ↦ t, analyticAt_id⟩

theorem w709147 : w357211 w094837 = HahnSeries.single 1 1 := by
  change HahnSeries.ofPowerSeries ℤ ℂ (w186983 fun t ↦ t) = _
  rw [w342942, HahnSeries.ofPowerSeries_X]

end w813411

end w387988
