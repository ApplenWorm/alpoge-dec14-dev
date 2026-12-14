module

public import P.M18949

@[expose] public section

open MeasureTheory

open scoped NNReal

noncomputable section

namespace w357961.w080701.w910652

theorem w577950 {L : ℝ} [Fact (0 < L)] {θ : AddCircle L}
    (hθ : DenseRange fun n : ℤ => n • θ) (ν : Measure (AddCircle L)) [IsFiniteMeasure ν]
    (h : ν.map (θ + ·) = ν) (h1 : ν Set.univ = ENNReal.ofReal L) : ν = volume := by
  have hp : MeasurePreserving (θ + ·) ν ν := ⟨measurable_const_add θ, h⟩
  have hm : MeasurePreserving (-θ + ·) ν ν := ⟨measurable_const_add _, by
    conv_lhs => rw [← h]
    rw [Measure.map_map (measurable_const_add _) (measurable_const_add _)]
    simp [Function.comp_def]⟩
  have w602897 : ∀ n : ℤ, ν.map ((n • θ) + ·) = ν := by
    rintro (n | n)
    · simpa [add_left_iterate] using (hp.iterate n).map_eq
    · rw [negSucc_zsmul, ← smul_neg, ← add_left_iterate]; exact (hm.iterate (n + 1)).map_eq
  have hinv : ∀ g, ν.map (g + ·) = ν := by
    intro g
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (measurable_const_add g).aemeasurable f.continuous.aestronglyMeasurable]
    have hc : Continuous fun g => ∫ x, f (g + x) ∂ν :=
      continuous_of_dominated (bound := fun _ => ‖f‖)
        (fun g => (f.continuous.comp (continuous_const_add g)).aestronglyMeasurable)
        (fun g => ae_of_all _ fun x => f.norm_coe_le_norm _) (integrable_const _)
        (ae_of_all _ fun x => (f.continuous.comp (continuous_id.add continuous_const)))
    refine congrFun (hθ.equalizer hc continuous_const (funext fun n => ?_)) g
    simp only [Function.comp_apply]
    rw [← integral_map (measurable_const_add _).aemeasurable f.continuous.aestronglyMeasurable,
      w602897]
  have : ν.IsAddLeftInvariant := ⟨hinv⟩
  have he := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  have hu := congrArg (· Set.univ) he
  simp only [Measure.smul_apply, AddCircle.measure_univ, h1] at hu
  have : (ν.addHaarScalarFactor volume : ENNReal) = 1 := (ENNReal.mul_eq_right
    (by simpa using (Fact.out : 0 < L)) ENNReal.ofReal_ne_top).1 hu.symm
  rw [he, ENNReal.smul_def, this, one_smul]

variable {p : ℕ} [hp : Fact p.Prime]

instance w943096 : Fact (0 < Real.log p) := ⟨Real.log_pos w459553⟩

def w772205 (p : ℕ) (μ : ℝ) : AddCircle (Real.log p) := (Real.log μ : ℝ)

def w298674 (p : ℕ) [Fact p.Prime] (x : AddCircle (Real.log p)) : ℝ :=
  Real.exp (AddCircle.measurableEquivIco (Real.log p) 0 x)

omit hp in
theorem w213719 : Measurable (w772205 p) :=
  AddCircle.measurable_mk'.comp Real.measurable_log

theorem w267889 : Measurable (w298674 p) :=
  Real.measurable_exp.comp
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ 0).measurable)

omit hp in
theorem w471595 {μ : ℝ} (h : μ ∈ Set.Ico (1 : ℝ) p) : Real.log μ ∈ Set.Ico 0 (0 + Real.log p) := by
  rw [zero_add]; exact ⟨Real.log_nonneg h.1, Real.log_lt_log (by linarith [h.1]) h.2⟩

theorem w764331 {μ : ℝ} (h : μ ∈ Set.Ico (1 : ℝ) p) : w298674 p (w772205 p μ) = μ := by
  change Real.exp (AddCircle.equivIco _ 0 (Real.log μ : AddCircle (Real.log p))) = μ
  rw [AddCircle.equivIco_coe_eq (w471595 h), Real.exp_log (by linarith [h.1])]

theorem w329857 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    (m.map (w772205 p)).map (w298674 p) = m := by
  rw [Measure.map_map w267889 w213719]
  conv_rhs => rw [← Measure.map_id (μ := m)]
  exact Measure.map_congr ((show ∀ᵐ x ∂m, x ∈ Set.Ico 1 (p : ℝ) from mem_ae_iff.2 h).mono
    fun μ hμ => w764331 hμ)

theorem w376669 {c μ : ℝ} (hc : 0 < c) (h : 0 < μ) :
    w772205 p (w645499 p c μ) = w772205 p c + w772205 p μ := by
  simp only [w772205]
  rw [w064686 (mul_pos hc h), Real.log_mul hc.ne' h.ne', ← AddCircle.coe_add, sub_eq_add_neg,
    AddCircle.coe_add _ (_ + _), add_eq_left, AddCircle.coe_eq_zero_iff]
  exact ⟨-⌊Real.logb p (c * μ)⌋, by simp⟩

theorem w134305 : (w099946 p).map Real.log = volume.restrict (Set.Ico 0 (0 + Real.log p)) := by
  ext s hs
  rw [Measure.map_apply Real.measurable_log hs, Measure.restrict_apply hs, w099946,
    withDensity_apply _ (Real.measurable_log hs),
    Measure.restrict_restrict (Real.measurable_log hs)]
  have w102701 :
      Real.log ⁻¹' s ∩ Set.Ico 1 (p : ℝ) = Real.exp '' (s ∩ Set.Ico 0 (0 + Real.log p)) := by
    ext x; constructor
    · rintro ⟨hx, hI⟩; exact ⟨Real.log x, ⟨hx, w471595 hI⟩, Real.exp_log (by linarith [hI.1])⟩
    · rintro ⟨t, ⟨ht, w846707, w326185⟩, rfl⟩
      exact ⟨by simpa using ht, Real.one_le_exp w846707,
        (Real.lt_log_iff_exp_lt (Nat.cast_pos.2 hp.out.pos)).1 (by simpa using w326185)⟩
  have h1 (x : ℝ) : ENNReal.ofReal |Real.exp x| * ENNReal.ofReal (Real.exp x)⁻¹ = 1 := by
    simp [← ENNReal.ofReal_mul (Real.exp_pos x).le, Real.exp_ne_zero]
  rw [w102701, lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ico)
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  simp_rw [h1, setLIntegral_one]

theorem w052187 : (w099946 p).map (w772205 p) = volume := by
  have : w772205 p = (QuotientAddGroup.mk : ℝ → AddCircle (Real.log p)) ∘ Real.log := rfl
  rw [this, ← Measure.map_map AddCircle.measurable_mk' Real.measurable_log, w134305,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (AddCircle.measurePreserving_mk _ 0).map_eq

omit hp in
theorem w388431 : w099946 p (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  unfold w099946
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self, measure_empty]

theorem w169999 (h3 : 3 ≤ p) : DenseRange fun n : ℤ => n • w772205 p √2 := by
  simp only [w772205]
  rw [AddCircle.denseRange_zsmul_coe_iff, Real.log_sqrt (by norm_num)]
  rintro ⟨q, hq⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : 0 < Real.log p := Real.log_pos w459553
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hq' : Real.log 2 * q.den = 2 * q.num * Real.log p := by
    rw [← Rat.num_div_den q] at hq; push_cast at hq; field_simp at hq; linarith
  have hnum : 0 < q.num := by exact_mod_cast (show (0 : ℝ) < q.num by nlinarith)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hnum.le
  rw [ha] at hq' hnum
  have ha0 : 0 < a := by omega
  have hpe : 2 ^ q.den = p ^ (2 * a) := by
    have : Real.log ((2 : ℝ) ^ q.den) = Real.log ((p : ℝ) ^ (2 * a)) := by
      rw [Real.log_pow, Real.log_pow]; push_cast at hq' ⊢; linear_combination hq'
    exact_mod_cast Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity))
      (Set.mem_Ioi.2 (by positivity)) this
  have := Nat.le_of_dvd (by norm_num)
    (hp.out.dvd_of_dvd_pow (n := q.den) (hpe ▸ dvd_pow_self p (by omega)) : p ∣ 2)
  omega

theorem w418380 (h3 : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (w645499 p √2) = m) : m = w099946 p := by
  have hν : (m.map (w772205 p)).map (w772205 p √2 + ·) = m.map (w772205 p) := by
    rw [Measure.map_map (measurable_const_add _) w213719]
    conv_rhs => rw [← h, Measure.map_map w213719 (w119225 _)]
    refine Measure.map_congr
      ((show ∀ᵐ x ∂m, x ∈ Set.Ico 1 (p : ℝ) from mem_ae_iff.2 h0).mono fun μ hμ => ?_)
    simp only [Function.comp_apply]
    rw [w376669 (by positivity) (by linarith [hμ.1])]
  have w860464 : (m.map (w772205 p)) Set.univ = ENNReal.ofReal (Real.log p) := by
    rw [Measure.map_apply w213719 MeasurableSet.univ, Set.preimage_univ, ← h1,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← w329857 h0, w577950 (w169999 h3) _ hν w860464, ← w052187,
    w329857 w388431]

end w357961.w080701.w910652
