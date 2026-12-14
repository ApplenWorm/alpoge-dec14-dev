module

public import P.M77103

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology Set

theorem w929388 {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {N : ℕ}
    (hN : 1 ≤ N) :
    ∫ v in Ioi (Real.log x),
        (w300364 (Real.log x) v - w300364 (Real.log x') v) * w943886 (rexp v) ≤
      ∑ p ∈ w943650 N, Real.log p *
          (w873176 (x / p) / x - w873176 (x' / p) / x') +
        12 * Real.log 4 * x' / N := by
  have hprime : ∀ p ∈ w943650 N, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hP := w039474
  have hQ := w001003 (w943650 N)
  have w227398 : ∀ v, w511291 (w943650 N) v ≤ Real.log 4 * rexp v := fun v =>
    (w310534 hprime v).trans (w114907 v)
  have w674330 := w304945 hx hxx hQ (w466054 _) w227398
  have hg0 : ∀ v, 0 ≤ w943886 (rexp v) - w511291 (w943650 N) v := fun v =>
    sub_nonneg.2 (w310534 hprime v)
  have w053551 : ∀ v, w943886 (rexp v) - w511291 (w943650 N) v ≤ Real.log 4 * rexp v :=
    fun v => by linarith [w114907 v, w466054 (w943650 N) v]
  have w399631 := w304945 hx hxx
    (g := fun v => w943886 (rexp v) - w511291 (w943650 N) v) (hP.sub hQ) hg0 w053551
  have w455624 : ∀ v, v ≤ Real.log N → w943886 (rexp v) - w511291 (w943650 N) v = 0 := by
    intro v w573381
    have w595136 : (0 : ℝ) < N := by exact_mod_cast hN
    have w000881 : rexp v < N + 1 := by
      have := (Real.exp_le_exp.2 w573381).trans_eq (Real.exp_log w595136)
      linarith
    rw [w185713 w000881, w511291, sub_self]
  have hsplit : ∫ v in Ioi (Real.log x),
      (w300364 (Real.log x) v - w300364 (Real.log x') v) * w943886 (rexp v) =
      (∫ v in Ioi (Real.log x), (w300364 (Real.log x) v - w300364 (Real.log x') v) *
        w511291 (w943650 N) v) +
      ∫ v in Ioi (Real.log x), (w300364 (Real.log x) v - w300364 (Real.log x') v) *
        (w943886 (rexp v) - w511291 (w943650 N) v) := by
    rw [← integral_add w674330 w399631]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hsplit, w723619 (fun p hp => (hprime p hp).pos) hx hxx]
  have htail := w848142 hx hxx (by exact_mod_cast hN) hg0 w053551 w455624
  linarith

theorem w866482 {δ : ℝ} (hδ : δ ≤ 1) (h : w870938 δ) : w598519 δ := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C + 6 * Real.log 4, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with x hx hx1
  obtain ⟨x', hx', Z, w512847, hsum⟩ := hx
  refine ⟨x', hx', fun S hS => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxx : x ≤ x' := by linarith
  have w235660 : 0 < x' := by linarith
  have w081952 : 1 ≤ Z := by nlinarith
  have w019127 : 0 < Z := by linarith
  have w455866 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hnn : ∀ p : ℕ, p.Prime → 0 ≤ Real.log p *
      (w873176 (x / p) / x - w873176 (x' / p) / x') :=
    fun p hp => mul_nonneg (Real.log_natCast_nonneg p)
      (w033480 hx1 hxx (by exact_mod_cast hp.pos))
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊Z⌋₊)]
  have hA : ∑ p ∈ S with p ≤ ⌊Z⌋₊, Real.log p *
      (w873176 (x / p) / x - w873176 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (w873176 (x / p) / x - w873176 (x' / p) / x') := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
      (fun p hp _ => hnn p (Finset.mem_filter.1 hp).2)
    obtain ⟨hpS, w903077⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨Finset.mem_Iic.2 w903077, hS p hpS⟩
  have w337249 : ∀ p ∈ S.filter (fun p => ¬p ≤ ⌊Z⌋₊), p.Prime := fun p hp =>
    hS p (Finset.mem_filter.1 hp).1
  have hB : ∑ p ∈ S with ¬p ≤ ⌊Z⌋₊, Real.log p *
      (w873176 (x / p) / x - w873176 (x' / p) / x') ≤
      12 * Real.log 4 * x' / Z := by
    rw [w723619 (fun p hp => (w337249 p hp).pos) hx1 hxx]
    refine w848142 hx1 hxx w081952 (w466054 _)
      (fun v => (w310534 w337249 v).trans (w114907 v)) (fun v w573381 => ?_)
    refine Finset.sum_eq_zero fun p hp => ?_
    have w903077 : Z < p := Nat.lt_of_floor_lt (not_le.1 (Finset.mem_filter.1 hp).2)
    have w463900 : Real.log Z < Real.log p := Real.log_lt_log w019127 w903077
    rw [max_eq_right (by linarith), mul_zero]
  have w821773 : 12 * Real.log 4 * x' / Z ≤ 6 * Real.log 4 * x ^ (-δ) := by
    have e1 : x' / Z ≤ 1 / (2 * x) := by
      rw [div_le_div_iff₀ w019127 (by positivity)]
      nlinarith
    have e2 : x⁻¹ ≤ x ^ (-δ) := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (-1 : ℝ) ≤ -δ)
      rwa [Real.rpow_neg_one] at this
    calc 12 * Real.log 4 * x' / Z = 12 * Real.log 4 * (x' / Z) := by ring
      _ ≤ 12 * Real.log 4 * (1 / (2 * x)) := by gcongr
      _ = 6 * Real.log 4 * x⁻¹ := by field_simp; ring
      _ ≤ 6 * Real.log 4 * x ^ (-δ) := by gcongr
  nlinarith

theorem w335584 {δ : ℝ} (w840034 : δ ≤ 1) (h : w598519 δ) :
    ∃ C : ℝ, ∀ᶠ t in atTop, ∃ t' ≥ t + Real.log 2,
      w630800 t' - w630800 t ≤ C * rexp (-δ * t) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually hC, eventually_ge_atTop 0] with t ht w846707
  obtain ⟨x', hx', hS⟩ := ht
  have hx1 : 1 ≤ rexp t := Real.one_le_exp w846707
  have hx0 : 0 < rexp t := Real.exp_pos t
  have hxx : rexp t ≤ x' := by linarith
  have w235660 : 0 < x' := by linarith
  refine ⟨Real.log x', ?_, ?_⟩
  · have h2 : Real.log (2 * rexp t) ≤ Real.log x' := Real.log_le_log (by positivity) hx'
    rw [Real.log_mul (by norm_num) hx0.ne', Real.log_exp] at h2
    linarith
  · have w759487 := w265916 hx1 hxx
    rw [Real.log_exp] at w759487
    have hbound : ∀ N : ℕ, 1 ≤ N → 4 * (Real.log x' - t) +
        (w630800 (Real.log x') - w630800 t) ≤
        4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) + 12 * Real.log 4 * x' / N := by
      intro N hN
      have h1 := w929388 hx1 hxx hN
      rw [Real.log_exp, w759487] at h1
      have h2 := hS (w943650 N) (fun p hp => (Finset.mem_filter.1 hp).2)
      linarith
    have hlim : Tendsto (fun N : ℕ => 4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ) +
        12 * Real.log 4 * x' / N) atTop (𝓝 (4 * Real.log (x' / rexp t) + C * rexp t ^ (-δ))) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (12 * Real.log 4 * x'))
    have hle := ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hbound)
    have w714531 : Real.log (x' / rexp t) = Real.log x' - t := by
      rw [Real.log_div w235660.ne' hx0.ne', Real.log_exp]
    have w462571 : rexp t ^ (-δ) = rexp (-δ * t) := by
      rw [Real.rpow_def_of_pos hx0, Real.log_exp]
      ring_nf
    rw [w714531, w462571] at hle
    linarith

end w883580
