module

public import P.M03765

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace w357961
namespace v767560
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def w333742 (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ := (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem w098658 {n : X} {b : ℝ} (h : Tendsto (w333742 γ n) atTop (𝓝 b)) : w427330 γ n = b := h.limUnder_eq

theorem w011339 {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g) (γ : ℝ≥0 → X) (n : X) :
    w427330 (fun t => g (γ t)) (g n) = w427330 γ n := by
  simp only [w427330, hg.dist_eq]

theorem w796493 (a : ℝ) : Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id |>.const_mul_atTop two_pos)

theorem w760464 (γ : ℝ≥0 → X) : w427330 γ (γ 0) = 0 :=
  w098658 (tendsto_const_nhds.congr fun t => by rw [w333742, sub_self, zero_div])

theorem w590403 (p : X) : w375085 (fun _ => p) 0 := fun _ _ => by rw [dist_self, zero_mul]

theorem w050269 (p n : X) : w427330 (fun _ => p) n = 0 :=
  w098658 ((w796493 (-dist n p ^ 2)).congr fun t => by simp [w333742])

theorem w375085.w697668 (h : w375085 γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  rw [h, NNReal.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.coe_nonneg]

variable [v767560 X]

theorem w375085.w660717 (h : w375085 γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = w281695 (γ 0) (γ t) (s / t) := by
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := w773463 (γ 0) (γ t) (γ s) (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [dist_comm (γ s) (γ 0), h.w697668, h.w697668, h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')] at cn
  have zero : (1 - (s : ℝ) / t) * (c * s) ^ 2 + s / t * (c * (t - s)) ^ 2 - s / t * (1 - s / t) * (c * t) ^ 2 = 0 := by
    field_simp
    ring
  rw [zero] at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm cn (sq_nonneg _)))

theorem w375085.w049265 (h : w375085 γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => w333742 γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  have hst' : (s : ℝ) ≤ t := hst
  have cn := w773463 (γ 0) (γ t) n (t := s / t) ⟨by positivity, (div_le_one ht').2 hst'⟩
  rw [← h.w660717 hst ht, h.w697668] at cn
  simp only [w333742, h.w697668, ← add_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (t : ℝ) * dist n (γ s) ^ 2 ≤
      (t - s) * dist n (γ 0) ^ 2 + s * dist n (γ t) ^ 2 - s * (t - s) * t * c ^ 2 := by
    refine (mul_le_mul_of_nonneg_left cn ht'.le).trans_eq ?_
    field_simp
  nlinarith

omit [v767560 X] in
theorem w375085.w598568 (h : w375085 γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ w333742 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0 : ℝ) < t := ht
  have w881442 := dist_triangle n (γ 0) (γ t)
  rw [h.w697668] at w881442
  have sq := pow_le_pow_left₀ dist_nonneg w881442 2
  rw [w333742, h.w697668, ← add_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem w375085.w556342 (h : w375085 γ c) (n : X) : Tendsto (w333742 γ n) atTop (𝓝 (w427330 γ n)) ∧
    ∀ t, 0 < t → w427330 γ n ≤ w333742 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  set g := fun t : ℝ≥0 => w333742 γ n t + dist n (γ 0) ^ 2 / (2 * t) with hg
  have anti : Antitone fun t : ℝ≥0 => g (max t 1) := fun s t hst =>
    h.w049265 n (lt_max_of_lt_right one_pos) (lt_max_of_lt_right one_pos) (max_le_max_right 1 hst)
  have bdd : BddBelow (range fun t : ℝ≥0 => g (max t 1)) :=
    ⟨_, by rintro _ ⟨t, rfl⟩; exact h.w598568 n (lt_max_of_lt_right one_pos)⟩
  have lim : Tendsto g atTop (𝓝 (⨅ t, g (max t 1))) := by
    refine (tendsto_atTop_ciInf anti bdd).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  have lim' : Tendsto (w333742 γ n) atTop (𝓝 (⨅ t, g (max t 1))) := by
    have := lim.sub (w796493 (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [w098658 lim']
  refine ⟨lim', fun t ht => le_of_tendsto lim ?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  exact h.w049265 n ht (ht.trans_le hs) hs

theorem w375085.w071807 (h : w375085 γ c) (n : X) : Tendsto (w333742 γ n) atTop (𝓝 (w427330 γ n)) :=
  (h.w556342 n).1

theorem w375085.w402216 (h : w375085 γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * w427330 γ n := by
  have := (h.w556342 n).2 1 one_pos
  rw [w333742, h.w697668, NNReal.coe_one] at this
  linarith

theorem w375085.w355450 (h : w375085 γ c) (h' : w375085 γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : (w427330 γ n - w427330 γ' n) - (w427330 γ n' - w427330 γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.w071807 n).sub (h'.w071807 n)).sub
    ((h.w071807 n').sub (h'.w071807 n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0 : ℝ) < t := ht
  have q := w098123 n n' (γ t) (γ' t)
  have := mul_le_mul_of_nonneg_left (hD t) (dist_nonneg (x := n) (y := n'))
  simp only [w333742, ← sub_div]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem w375085.w755497 (h : w375085 γ c) (h' : w375085 γ' c') {D : ℝ} (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t)
    (n n' : X) : |(w427330 γ n - w427330 γ' n) - (w427330 γ n' - w427330 γ' n')| ≤ D * dist n n' := by
  have h₁ := h.w355450 h' hD n n'
  have h₂ := h.w355450 h' hD n' n
  rw [dist_comm n' n] at h₂
  exact abs_le.2 ⟨by linarith, h₁⟩

theorem w375085.w520789 (h : w375085 γ c) (n n' : X) : |w427330 γ n - w427330 γ n'| ≤ c * dist n n' := by
  simpa only [w050269, sub_zero] using h.w755497 (w590403 (γ 0))
    (fun t => by rw [dist_comm, h.w697668]) n n'

theorem w375085.w139259 (h : w375085 γ c) : Continuous (w427330 γ) :=
  (LipschitzWith.of_dist_le' (K := c) fun n n' => h.w520789 n n').continuous

theorem w375085.w555911 (h : w375085 γ c) (ξ : ℝ≥0) (n : X) : w427330 (fun t => γ (t * ξ)) n = ξ * w427330 γ n := by
  rcases eq_zero_or_pos ξ with rfl | hξ
  · simp only [mul_zero, w050269, NNReal.coe_zero, zero_mul]
  have w474137 : (0 : ℝ) < ξ := hξ
  have lim : Tendsto (fun t : ℝ≥0 => t * ξ) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    simpa using (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const w474137
  refine w098658 ((((h.w071807 n).comp lim).const_mul (ξ : ℝ)).congr fun t => ?_)
  simp only [w333742, Function.comp, zero_mul, NNReal.coe_mul]
  rcases eq_or_lt_of_le t.coe_nonneg with e | e
  · simp [← e]
  · field_simp

end v767560
end w357961
