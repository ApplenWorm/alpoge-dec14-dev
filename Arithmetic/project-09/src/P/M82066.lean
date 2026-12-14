module

public import P.M89238
public import P.M52437
import P.M55032

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace w357961

private theorem v154376 (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem w378077 (d ϑ : ℝ) : Integrable (fun z => max (d * z - ϑ) 0) (gaussianReal 0 1) :=
  ((v154376 d).sub (integrable_const ϑ)).sup (integrable_const 0)

theorem w402488 {d : ℝ} (hd : 0 ≤ d) (ϑ : ℝ) : w480239 d (d * ϑ) = d * w480239 1 ϑ := by
  simp only [w480239, ← integral_const_mul, mul_max_of_nonneg _ _ hd, one_mul, mul_sub, mul_zero]

theorem w465743 {d : ℝ} (hd : 0 ≤ d) :
    ∫ r in Ioi (0 : ℝ), w480239 d r = d ^ 2 * ∫ r in Ioi (0 : ℝ), w480239 1 r := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr => by simp [w480239, le_of_lt hr]]
    simp
  · have := integral_comp_mul_left_Ioi (w480239 d) 0 hd
    simp only [w402488 hd.le, integral_const_mul, mul_zero, smul_eq_mul] at this
    rw [sq, mul_assoc, this, mul_inv_cancel_left₀ hd.ne']

theorem w886614 (d β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    Tendsto (fun ξ => w480239 (ξ * d) (ξ * β - φ) - w480239 (ξ * d) (ξ * β)) atTop
      (𝓝 (φ * w228818 d β)) := by
  have hm : MeasurableSet {z : ℝ | β ≤ d * z} := measurableSet_le measurable_const (by fun_prop)
  simp only [w480239, ← integral_sub (w378077 _ _) (w378077 _ _)]
  rw [w228818, mul_comm φ, ← smul_eq_mul, ← integral_indicator_const φ hm]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => φ) (.of_forall fun ξ => ?_)
    (.of_forall fun ξ => .of_forall fun z => ?_) (integrable_const φ) (.of_forall fun z => ?_)
  · exact ((w378077 _ _).sub (w378077 _ _)).aestronglyMeasurable
  · refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [show ξ * d * z - (ξ * β - φ) - (ξ * d * z - ξ * β) = φ by ring, abs_of_nonneg hφ]
  · refine tendsto_const_nhds.congr' ?_
    by_cases h : β ≤ d * z
    · filter_upwards [eventually_ge_atTop 0] with ξ hξ
      have := mul_le_mul_of_nonneg_left h hξ
      rw [indicator_of_mem (show z ∈ {z | β ≤ d * z} from h), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · filter_upwards [(tendsto_id.atTop_mul_const (sub_pos.2 (not_le.1 h))).eventually_ge_atTop φ] with ξ hξ
      rw [id] at hξ
      rw [indicator_of_notMem (show z ∉ {z | β ≤ d * z} from h), max_eq_right (by linarith),
        max_eq_right (by linarith), sub_self]

theorem w493911 (β : ℝ) : w228818 0 β = if β ≤ 0 then 1 else 0 := by
  split_ifs with h <;> simp [w228818, h]

theorem w218560 (d : ℝ) : Integrable fun b => w228818 d b - if b < 0 then (1 : ℝ) else 0 :=
  w095578 (by fun_prop) (v154376 d)

theorem w812549 (d : ℝ) : ∫ b, (w228818 d b - if b < 0 then (1 : ℝ) else 0) = 0 := by
  refine (w785086 (by fun_prop) (v154376 d)).trans ?_
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

end w357961
