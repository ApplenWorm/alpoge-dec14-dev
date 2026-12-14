module

public import P.M42182

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701

variable {p : ℕ} [Fact p.Prime]

private def w860202 (p : ℕ) (t : ℝ) : ℝ := 2 * ((p + 1) / 2 - (p : ℝ) ^ Int.fract t) ^ 2
private lemma w666369 (hp : 1 < p) : Continuous (w860202 p) := by
  have hs : Continuous fun y : ℝ => 2 * ((p + 1) / 2 - (p : ℝ) ^ y) ^ 2 := by
    fun_prop (disch := exact_mod_cast (zero_lt_one.trans hp).ne')
  exact hs.continuousOn.comp_fract'' (by simp only [Real.rpow_zero, Real.rpow_one]; ring)
private lemma w904109 : Function.Periodic (w860202 p) 1 := fun t => by simp [w860202]
private lemma w960453 (hp : 1 < p) : ∃ C, ∀ t, ‖w860202 p t‖ ≤ C :=
  let ⟨C, hC⟩ :=
    (w904109.compact_of_continuous one_ne_zero (w666369 hp)).isBounded.exists_norm_le
  ⟨C, fun t => hC _ (Set.mem_range_self t)⟩
private def w319751 (p : ℕ) (m : Measure ℝ) (u : ℝ) : ℝ := ∫ μ, w860202 p (Real.logb p μ - u) ∂m
private lemma w381709 {m : Measure ℝ} (hp : 1 < p) (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ}
    (hl : 0 < l) : ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m =
      l ^ 2 * w319751 p m (Real.logb p l) := by
  have w055743 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have hb1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne'
  rw [w319751, ← integral_const_mul]
  refine integral_congr_ae ((ae_iff.2 hm : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ)).mono fun μ hμ => ?_)
  have hμ0 : 0 < μ := one_pos.trans_le hμ.1
  have hc : ((⌈Real.logb p (l / μ)⌉ : ℤ) : ℝ) =
      Real.logb p (l / μ) + Int.fract (Real.logb p μ - Real.logb p l) := by
    rw [Int.fract, Real.logb_div hl.ne' hμ0.ne', show Real.logb p μ - Real.logb p l =
      -(Real.logb p l - Real.logb p μ) by ring, Int.floor_neg]; push_cast; ring
  dsimp only
  rw [← Real.rpow_intCast, hc, Real.rpow_add w055743, Real.rpow_logb w055743 hb1 (div_pos hl hμ0)]
  simp only [w860202]; field_simp
private lemma w878711 {m : Measure ℝ} [IsFiniteMeasure m] (hp : 1 < p) (a : ℝ) :
    ∫ u in a..a + 1, w319751 p m u = ∫ _μ, (∫ t in (0 : ℝ)..1, w860202 p t) ∂m := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  unfold w319751
  rw [integral_integral_swap]
  · congr 1 with v
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_left
      (fun x => w860202 p x), show Real.logb p v - a = Real.logb p v - (a + 1) + 1 by ring,
      w904109.intervalIntegral_add_eq, zero_add]
  · obtain ⟨C, hC⟩ := w960453 hp
    refine Integrable.of_bound ?_ C (.of_forall fun _ => hC _)
    exact ((w666369 hp).measurable.comp (by unfold Real.logb; fun_prop)).aestronglyMeasurable
private lemma w188886 {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m'] (hp : 1 < p)
    (w749115 : m Set.univ = m' Set.univ) (hk : ∀ u, w319751 p m u ≤ w319751 p m' u) (u : ℝ) :
    w319751 p m u = w319751 p m' u := by
  obtain ⟨C, hC⟩ := w960453 hp
  have hc : ∀ (n : Measure ℝ) [IsFiniteMeasure n], Continuous (w319751 p n) := fun n _ =>
    continuous_of_dominated (fun u => ((w666369 hp).measurable.comp
      (by unfold Real.logb; fun_prop)).aestronglyMeasurable)
      (fun _ => .of_forall fun _ => hC _) (integrable_const C)
      (.of_forall fun _ => (w666369 hp).comp (continuous_const.sub continuous_id))
  set F := fun u => w319751 p m' u - w319751 p m u
  have hF : Continuous F := (hc m').sub (hc m)
  have hint : ∫ x in (u - 1 / 2)..(u - 1 / 2) + 1, F x = 0 := by
    rw [intervalIntegral.integral_sub ((hc m').intervalIntegrable _ _)
      ((hc m).intervalIntegrable _ _),
      w878711 hp, w878711 hp]
    simp [integral_const, Measure.real, w749115]
  rw [intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sub_nonneg.2 (hk x)) (hF.intervalIntegrable _ _),
    Set.Ioc_eq_empty_of_le (le_add_of_nonneg_right zero_le_one), Set.union_empty] at hint
  have := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hint)
    isOpen_Ioo hF.continuousOn continuousOn_const (x := u) ⟨by linarith, by linarith⟩
  simp at this; linarith

theorem w450752 {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (hm : m Set.univ = m' Set.univ) (le : ∀ l : ℝ≥0, 0 < l →
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m ≤
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m') : m = m' := by
  have hp : 1 < p := Nat.Prime.one_lt Fact.out
  have w055743 : (0 : ℝ) < p := by exact_mod_cast zero_lt_one.trans hp
  have w884645 : ∀ u, w319751 p m u ≤ w319751 p m' u := by
    intro u
    have hpos : (0 : ℝ) < (p : ℝ) ^ u := Real.rpow_pos_of_pos w055743 u
    have hh := le _ (Real.toNNReal_pos.2 hpos)
    rw [Real.coe_toNNReal _ hpos.le, w381709 hp h hpos, w381709 hp h' hpos,
      Real.logb_rpow w055743 (by exact_mod_cast hp.ne')] at hh
    exact le_of_mul_le_mul_left hh (pow_pos hpos 2)
  refine w357961.w080701.w072927 h h' fun l hl => ?_
  simp only [w357961.w080701.w354910.w617790, w357961.w080701.w354910.const, w357961.w080701.w354910.w747087,
    NNReal.coe_eq_zero, hl.ne', ite_false]
  rw [w381709 hp h (NNReal.coe_pos.2 hl), w381709 hp h' (NNReal.coe_pos.2 hl),
    w188886 hp hm w884645]

end w357961.w080701
