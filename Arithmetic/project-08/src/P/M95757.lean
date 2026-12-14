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
  simp only [w282760, fun a => w644840 (h a), integral_zero]

theorem w878745 (x : w560912 L) : w823143 x x = 0 := by
  have zero : ∫ r in Ioi (0:ℝ), w282760 x x r = 0 := setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
    w952545 fun a => x.anti (sub_le_self a (le_of_lt hr))
  simpa [zero] using w398145 x x

theorem w102505 (x y z : w560912 L) (r r' : ℝ) : w282760 x z (r + r') ≤ w282760 x y r + w282760 y z r' := by
  have shift : w282760 y z r' = ∫ a, rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integral_sub_right_eq_self (fun a => rel (y.step a) (z.step (a - r'))) r).symm
  have int : Integrable fun a => rel (y.step (a - r)) (z.step (a - r - r')) :=
    (w170618 y z r').comp_sub_right r
  rw [shift, w282760, w282760, ← integral_add (w170618 x y r) int]
  refine integral_mono (w170618 x z _) ((w170618 x y r).add int) fun a => ?_
  simp only [sub_add_eq_sub_sub]
  exact w668624 _ _ _

theorem w599543 (x y z : w560912 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), w282760 x z r ≤ s⁻¹ * (∫ r in Ioi (0:ℝ), w282760 x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), w282760 y z r := by
  have int : ∀ (x y : w560912 L) {s : ℝ}, 0 < s → IntegrableOn (fun r => w282760 x y (s * r)) (Ioi 0) := fun x y s hs =>
    (integrableOn_Ioi_comp_mul_left_iff (w282760 x y) 0 hs).2 (by simpa using w119537 x y)
  have scale : ∀ (x y : w560912 L) {s : ℝ}, 0 < s →
      s⁻¹ * ∫ r in Ioi (0:ℝ), w282760 x y r = ∫ r in Ioi (0:ℝ), w282760 x y (s * r) := fun x y s hs => by
    rw [integral_comp_mul_left_Ioi (w282760 x y) 0 hs, mul_zero, smul_eq_mul]
  rw [scale x y hs, scale y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine integral_mono (w119537 x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have := w102505 x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at this

theorem w903319 (x y z : w560912 L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    w823143 x z ^ 2 ≤ s⁻¹ * w823143 x y ^ 2 + t⁻¹ * w823143 y z ^ 2 := by
  have h₁ := w599543 x y z hs ht h
  have h₂ := w599543 z y x ht hs (by linarith)
  simp only [w398145]
  linarith

theorem w086928 (x y z : w560912 L) : w823143 x z ≤ w823143 x y + w823143 y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = w823143 x y + ε / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = w823143 y z + ε / 2 := ⟨_, rfl⟩
  have a₀ : 0 < a := by linarith [w643000 x y]
  have b₀ : 0 < b := by linarith [w643000 y z]
  have le : w823143 x z ^ 2 ≤ (a + b) ^ 2 :=
    calc w823143 x z ^ 2 ≤ (a / (a + b))⁻¹ * w823143 x y ^ 2 + (b / (a + b))⁻¹ * w823143 y z ^ 2 :=
          w903319 x y z (by positivity) (by positivity) (by field_simp)
      _ ≤ (a / (a + b))⁻¹ * a ^ 2 + (b / (a + b))⁻¹ * b ^ 2 := by
          gcongr <;> first | exact w643000 _ _ | linarith
      _ = (a + b) ^ 2 := by field_simp
  linarith [abs_le_of_sq_le_sq' le (by positivity)]

theorem w012724 (x y : w560912 L) : Measurable fun a => v560712 (x.step a) (y.step a) := by
  simpa only [w189959, sub_zero] using (w065896 x y 0).fun_add (w065896 y x 0)

theorem w465192 (x y : w560912 L) :
    ∫⁻ a, ENNReal.ofReal (v560712 (x.step a) (y.step a)) = ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂w663959 x y := by
  have h₁ := w654182 x y 0
  have h₂ := w654182 y x 0
  have m₁ := w065896 x y 0
  rw [w240448 x y, lintegral_map (by fun_prop) measurable_swap] at h₂
  simp only [sub_zero, Prod.fst_swap, Prod.snd_swap] at h₁ h₂ m₁
  simp only [w189959, fun a b => ENNReal.ofReal_add (w858848 (L := L) a b) (w858848 b a)]
  rw [lintegral_add_left m₁.ennreal_ofReal, h₁, h₂, ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rcases le_total p.1 p.2 with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonneg (sub_nonneg.2 h)]

theorem w543354 (x y : w560912 L) : Integrable fun a => v560712 (x.step a) (y.step a) := by
  have int : Integrable fun a => rel (x.step a) (y.step (a - 0)) + rel (y.step a) (x.step (a - 0)) :=
    (w170618 x y 0).add (w170618 y x 0)
  simpa only [w189959, sub_zero] using int

theorem w193915 (x y : w560912 L) : ∫ a, v560712 (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂w663959 x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => w678893 _ _) (w543354 x y).1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => abs_nonneg _) (by fun_prop), w465192]

theorem w392131 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  have int := hf.integrable one_le_two
  have w098123 : ∀ t : ℝ, 0 ≤ μ.real univ * (t * t) + (-2 * ∫ ω, f ω ∂μ) * t + ∫ ω, f ω ^ 2 ∂μ := fun t => by
    have expand : ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ =
        μ.real univ * (t * t) + (-2 * t) * (∫ ω, f ω ∂μ) + ∫ ω, f ω ^ 2 ∂μ := by
      have lin : Integrable (fun ω => t * t + (-2 * t) * f ω) μ := (integrable_const _).add (int.const_mul _)
      rw [integral_add lin hf.integrable_sq,
        integral_add (integrable_const _) (int.const_mul _), integral_const, integral_const_mul, smul_eq_mul]
    have nonneg : 0 ≤ ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ :=
      integral_nonneg fun ω => by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (t - f ω)]
    linarith
  have := discrim_le_zero w098123
  rw [discrim] at this
  linarith

theorem w575189 (x y : w560912 L) : ∫ a, v560712 (x.step a) (y.step a) ≤ √(v296260 L) * w823143 x y := by
  have cs := w392131 (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 (w663959 x y) from (w353645 x y).abs)
  simp only [sq_abs, ← w616879, w650176] at cs
  rw [w193915]
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (w643000 x y))).2
  rwa [mul_pow, Real.sq_sqrt w694147.w009076]

theorem w942991 {x y : w560912 L} (h : w823143 x y = 0) : x = y := by
  have zero : ∫ a, v560712 (x.step a) (y.step a) = 0 :=
    le_antisymm (by simpa [h] using w575189 x y) (integral_nonneg fun a => w678893 _ _)
  rw [integral_eq_zero_iff_of_nonneg (fun a => w678893 _ _) (w543354 x y)] at zero
  exact w014939 (Measure.dense_of_ae zero) fun a ha => w015167 ha

end w357961.w371586
