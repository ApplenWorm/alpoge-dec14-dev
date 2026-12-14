module

public import P.M03765

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace w357961
namespace v767560
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def w333742 (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ :=
  (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem w098658 {n : X} {b : ℝ} (h : Tendsto (w333742 γ n) atTop (𝓝 b)) : w427330 γ n = b :=
  h.limUnder_eq

theorem w011339 {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g)
    (γ : ℝ≥0 → X) (n : X) :
    w427330 (fun t => g (γ t)) (g n) = w427330 γ n := by
  simp only [w427330, hg.dist_eq]

theorem w796493 (a : ℝ) :
    Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop two_pos)

theorem w760464 (γ : ℝ≥0 → X) : w427330 γ (γ 0) = 0 := by
  apply w098658
  have e : w333742 γ (γ 0) = fun _ => 0 := by funext t; simp [w333742]
  rw [e]
  exact tendsto_const_nhds

theorem w590403 (p : X) : w375085 (fun _ => p) 0 := by
  intro s t; simp

theorem w050269 (p n : X) : w427330 (fun _ => p) n = 0 := by
  apply w098658
  convert w796493 (-(dist n p ^ 2)) using 1
  funext t; simp [w333742, neg_div]

theorem w375085.w697668 (h : w375085 γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  simp [h 0 t]

private theorem w375085.w355327 (h : w375085 γ c) : 0 ≤ c := by
  have h1 := h.w697668 1
  rw [NNReal.coe_one, mul_one] at h1
  rw [← h1]; exact dist_nonneg

variable [v767560 X]

theorem w375085.w660717 (h : w375085 γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = w281695 (γ 0) (γ t) (s / t) := by
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have hs' : (0:ℝ) ≤ s := s.2
  have hd : dist (γ s) (γ t) = c * (t - s) := by
    rw [h s t, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')]
  apply w626702 ⟨div_nonneg hs' ht'.le, (div_le_one ht').2 hst'⟩
  · rw [h.w697668, h.w697668]; apply le_of_eq; field_simp
  · rw [hd, h.w697668]; apply le_of_eq; field_simp

theorem w375085.w049265 (h : w375085 γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => w333742 γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0:ℝ) < s := hs
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have w621878 := w773463 (γ 0) (γ t) n (t := (s:ℝ) / t)
    ⟨div_nonneg hs'.le ht'.le, (div_le_one ht').2 hst'⟩
  rw [← h.w660717 hst ht, h.w697668] at w621878
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (s:ℝ) / t := ⟨_, rfl⟩
  rw [← hτ] at w621878
  have w479874 : (s:ℝ) = τ * t := by rw [hτ, div_mul_cancel₀ _ ht'.ne']
  simp only [w333742, h.w697668]
  rw [← add_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), w479874]
  nlinarith [mul_le_mul_of_nonneg_left w621878 ht'.le]

omit [v767560 X] in
theorem w375085.w598568 (h : w375085 γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ w333742 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0:ℝ) < t := ht
  have hc := h.w355327
  have w631905 : dist n (γ t) ≤ dist n (γ 0) + c * t :=
    (dist_triangle _ _ _).trans_eq (by rw [h.w697668])
  have h0 : 0 ≤ dist n (γ t) := dist_nonneg
  simp only [w333742, h.w697668]
  rw [← add_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul w631905 w631905 h0 (by positivity)]

theorem w375085.w556342 (h : w375085 γ c) (n : X) :
    Tendsto (w333742 γ n) atTop (𝓝 (w427330 γ n)) ∧
    ∀ t, 0 < t → w427330 γ n ≤ w333742 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have : Nonempty (Ioi (0:ℝ≥0)) := ⟨⟨1, one_pos⟩⟩
  have hbdd : BddBelow (range fun t : Ioi (0:ℝ≥0) =>
      w333742 γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0))) :=
    ⟨-(c * dist n (γ 0)), by rintro _ ⟨t, rfl⟩; exact h.w598568 n t.2⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ⨅ t : Ioi (0:ℝ≥0), w333742 γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0)) :=
    ⟨_, rfl⟩
  have hle : ∀ t : ℝ≥0, 0 < t → L ≤ w333742 γ n t + dist n (γ 0) ^ 2 / (2 * t) := fun t ht =>
    hL ▸ ciInf_le hbdd ⟨t, ht⟩
  have hF : Tendsto (fun t : ℝ≥0 => w333742 γ n t + dist n (γ 0) ^ 2 / (2 * t)) atTop (𝓝 L) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with t ht using ha.trans_le (hle t ht)
    · rw [hL] at hb
      obtain ⟨t₀, ht₀⟩ := exists_lt_of_ciInf_lt hb
      have h0 : (0:ℝ≥0) < t₀ := t₀.2
      filter_upwards [eventually_ge_atTop (t₀ : ℝ≥0)] with t ht
      exact (h.w049265 n h0 (show (0:ℝ≥0) < t from h0.trans_le ht) ht).trans_lt ht₀
  have hQ : Tendsto (w333742 γ n) atTop (𝓝 L) := by
    have := hF.sub (w796493 (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [w098658 hQ]
  exact ⟨hQ, hle⟩

theorem w375085.w071807 (h : w375085 γ c) (n : X) : Tendsto (w333742 γ n) atTop (𝓝 (w427330 γ n)) :=
  (h.w556342 n).1

theorem w375085.w402216 (h : w375085 γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * w427330 γ n := by
  have := (h.w556342 n).2 1 one_pos
  simp only [w333742, h.w697668, NNReal.coe_one, mul_one] at this
  linarith

theorem w375085.w355450 (h : w375085 γ c) (h' : w375085 γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    (w427330 γ n - w427330 γ' n) - (w427330 γ n' - w427330 γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.w071807 n).sub (h'.w071807 n)).sub
    ((h.w071807 n').sub (h'.w071807 n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0:ℝ) < t := ht
  have hq := w098123 n n' (γ t) (γ' t)
  have hm := mul_le_mul_of_nonneg_left (hD t)
    (mul_nonneg zero_le_two (dist_nonneg (x := n) (y := n')))
  have e : ∀ a b d e : ℝ, a / (2 * t) - b / (2 * t) - (d / (2 * t) - e / (2 * t)) =
      (a - b - (d - e)) / (2 * t) := by intros; ring
  simp only [w333742]
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

theorem w375085.w755497 (h : w375085 γ c) (h' : w375085 γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    |(w427330 γ n - w427330 γ' n) - (w427330 γ n' - w427330 γ' n')| ≤ D * dist n n' := by
  refine abs_sub_le_iff.2 ⟨h.w355450 h' hD n n', ?_⟩
  rw [dist_comm]; exact h.w355450 h' hD n' n

theorem w375085.w520789 (h : w375085 γ c) (n n' : X) : |w427330 γ n - w427330 γ n'| ≤ c * dist n n' := by
  have := h.w755497 (w590403 (γ 0)) (D := c)
    (fun t => (dist_comm _ _).trans_le (h.w697668 t).le) n n'
  simpa [w050269] using this

theorem w375085.w139259 (h : w375085 γ c) : Continuous (w427330 γ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c, h.w355327⟩) fun n n' => by
    rw [Real.dist_eq]; exact h.w520789 n n').continuous

theorem w375085.w555911 (h : w375085 γ c) (ξ : ℝ≥0) (n : X) :
    w427330 (fun t => γ (t * ξ)) n = ξ * w427330 γ n := by
  rcases eq_zero_or_pos ξ with hξ | hξ
  · subst hξ; simp [w050269]
  · apply w098658
    have w474137 : (0:ℝ) < ξ := hξ
    refine (((h.w071807 n).comp (tendsto_id.atTop_mul_const hξ)).const_mul (ξ:ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0:ℝ) < t := ht
    simp only [Function.comp, id, w333742, zero_mul, NNReal.coe_mul]
    field_simp

end v767560
end w357961
