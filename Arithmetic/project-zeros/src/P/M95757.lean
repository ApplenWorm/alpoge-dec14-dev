module

public import P.M60512

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace w357961.w371586
open w919496 w560912
variable {L : Type*} [w694147 L]

theorem w643000 (x y : w560912 L) : 0 ≤ w823143 x y := Real.sqrt_nonneg _

theorem w952545 {x y : w560912 L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : w282760 x y r = 0 := by
  simp [w560912.w282760, w919496.w644840 (h _)]

theorem w878745 (x : w560912 L) : w823143 x x = 0 := by
  rw [w823143, setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Ioi 0) => by
    rw [w952545 fun a => x.anti (by linarith [mem_Ioi.1 hr] : a - r ≤ a), add_zero]]
  simp

theorem w102505 (x y z : w560912 L) (r r' : ℝ) : w282760 x z (r + r') ≤ w282760 x y r + w282760 y z r' := by
  have h2 := (w170618 y z r').comp_sub_right r
  unfold w560912.w282760
  rw [← integral_sub_right_eq_self (fun a => w919496.rel (y.step a) (z.step (a - r'))) r,
    ← integral_add (w170618 x y r) h2]
  refine integral_mono (w170618 x z _) ((w170618 x y r).add h2) fun a => ?_
  simpa only [sub_sub] using w919496.w668624 (x.step a) (y.step (a - r)) (z.step (a - r - r'))

theorem w599543 (x y z : w560912 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), w282760 x z r ≤
      s⁻¹ * (∫ r in Ioi (0:ℝ), w282760 x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), w282760 y z r := by
  have key : ∀ (u v : w560912 L) {c : ℝ}, 0 < c →
      ∫ r in Ioi (0:ℝ), w282760 u v (c * r) = c⁻¹ * ∫ r in Ioi (0:ℝ), w282760 u v r := fun u v c hc => by
    rw [integral_comp_mul_left_Ioi (w282760 u v) 0 hc, mul_zero, smul_eq_mul]
  have int : ∀ (u v : w560912 L) {c : ℝ}, 0 < c → IntegrableOn (fun r => w282760 u v (c * r)) (Ioi 0) :=
    fun u v c hc => (integrableOn_Ioi_comp_mul_left_iff (w282760 u v) 0 hc).2 (by
      simpa using w119537 u v)
  rw [← key x y hs, ← key y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine setIntegral_mono (w119537 x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have e := w102505 x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at e

theorem w903319 (x y z : w560912 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    w823143 x z ^ 2 ≤ s⁻¹ * w823143 x y ^ 2 + t⁻¹ * w823143 y z ^ 2 := by
  simp only [w398145]
  linarith [w599543 x y z hs ht h, w599543 z y x ht hs (by linarith)]

private theorem w001445 {x y : w560912 L} (h : w823143 x y = 0) (a : ℝ) : x.step a ≤ y.step a := by
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun p : ℝ × ℝ => (p.1 - p.2) ^ 2)
    (fun p => sq_nonneg _) (w353645 x y).integrable_sq).1 (by rw [← w616879, h]; norm_num)
  have hd : w663959 x y (Ici a ×ˢ Iio a) = 0 := measure_mono_null (fun p hp =>
    (pow_pos (sub_pos.2 (lt_of_lt_of_le hp.2 hp.1)) 2).ne') (ae_iff.1 hae)
  exact w919496.w427529 (ENNReal.ofReal_eq_zero.1 ((w399117 x y a a).symm.trans hd))

theorem w942991 {x y : w560912 L} (h : w823143 x y = 0) : x = y :=
  w560912.ext (funext fun a => le_antisymm (w001445 h a)
    (w001445 (by simpa only [w823143, add_comm] using h) a))

theorem w086928 (x y z : w560912 L) : w823143 x z ≤ w823143 x y + w823143 y z := by
  rcases (w643000 x y).eq_or_lt with h0 | ha
  · simp [w942991 h0.symm, w878745]
  rcases (w643000 y z).eq_or_lt with h0 | hb
  · simp [w942991 h0.symm, w878745]
  have hab := add_pos ha hb
  have key := w903319 x y z (div_pos ha hab) (div_pos hb hab) (by field_simp)
  rw [inv_div, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div, sq (w823143 x y), sq (w823143 y z),
    ← mul_assoc, ← mul_assoc, mul_div_cancel_right₀ _ ha.ne', mul_div_cancel_right₀ _ hb.ne'] at key
  nlinarith [w643000 x z]

theorem w012724 (x y : w560912 L) : Measurable fun a => v560712 (x.step a) (y.step a) := by
  simpa only [w189959, sub_zero, Pi.add_def] using (w065896 x y 0).add (w065896 y x 0)

private theorem w152609 (u : ℝ) :
    ENNReal.ofReal |u| = ENNReal.ofReal u + ENNReal.ofReal (-u) := by
  rcases le_total 0 u with h | h <;>
    simp [h, abs_of_nonneg, abs_of_nonpos, ENNReal.ofReal_of_nonpos]

theorem w465192 (x y : w560912 L) :
    ∫⁻ a, ENNReal.ofReal (v560712 (x.step a) (y.step a)) =
      ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂w663959 x y := by
  have e1 := w654182 x y 0
  have e2 := w654182 y x 0
  have h0 := w065896 x y 0
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 - p.2) :=
    (measurable_fst.sub measurable_snd).ennreal_ofReal
  simp only [sub_zero] at e1 e2 h0
  rw [w240448, lintegral_map hm measurable_swap] at e2
  simp_rw [w189959, w152609, ENNReal.ofReal_add (w919496.w858848 _ _) (w919496.w858848 _ _)]
  rw [lintegral_add_left h0.ennreal_ofReal, lintegral_add_left hm, e1, e2]
  simp only [Prod.fst_swap, Prod.snd_swap, neg_sub]

theorem w543354 (x y : w560912 L) : Integrable fun a => v560712 (x.step a) (y.step a) := by
  exact ((w170618 x y 0).add (w170618 y x 0)).congr
    (.of_forall fun a => by simp [w189959])

theorem w193915 (x y : w560912 L) : ∫ a, v560712 (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂w663959 x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => w678893 _ _)
      (w012724 x y).aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun p : ℝ × ℝ => abs_nonneg (p.1 - p.2)) (by fun_prop), w465192]

theorem w392131 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hm : 0 < μ.real univ := measureReal_univ_pos
  set m := μ.real univ
  set I := ∫ ω, f ω ∂μ
  have hA := hf.integrable_sq.const_mul (m ^ 2)
  have hB := (hf.integrable one_le_two).const_mul (2 * m * I)
  have key : 0 ≤ ∫ ω, m ^ 2 * f ω ^ 2 - 2 * m * I * f ω + I ^ 2 ∂μ :=
    integral_nonneg fun ω => by rw [Pi.zero_apply]; nlinarith [sq_nonneg (m * f ω - I)]
  rw [integral_add (f := fun ω => m ^ 2 * f ω ^ 2 - 2 * m * I * f ω) (hA.sub hB)
    (integrable_const _), integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at key
  nlinarith

theorem w575189 (x y : w560912 L) : ∫ a, v560712 (x.step a) (y.step a) ≤ √(v296260 L) * w823143 x y := by
  have h := w392131 (w353645 x y).norm
  simp only [Real.norm_eq_abs, sq_abs, w650176] at h
  rw [← w616879] at h
  rw [← Real.sqrt_sq (w643000 x y), ← Real.sqrt_mul w694147.w009076, w193915]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

end w357961.w371586
