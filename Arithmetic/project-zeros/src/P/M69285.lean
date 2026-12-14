module

public import Mathlib

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

noncomputable def w137662 (n : ℕ) : ℂ := if n.Prime then (Real.log n : ℂ) else 0

noncomputable def w463651 : ℕ → ℂ :=
  (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) - w137662

lemma w257296 (n : ℕ) :
    ‖w137662 n‖ ≤ ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ := by
  unfold w137662
  split_ifs with hn
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hn]
  · simp

lemma w214346 {s : ℂ} (hs : 1 < s.re) : LSeriesSummable w137662 s :=
  Summable.of_norm_bounded (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
    fun n => LSeries.norm_term_le s (w257296 n)

lemma w771607 (s : ℂ) :
    ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-s) = LSeries w137662 s := by
  rw [LSeries]
  rw [← Function.Injective.tsum_eq (g := fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective]
  · congr 1 with p
    rw [LSeries.term_of_ne_zero p.prop.ne_zero, w137662, ite_eq_left p.prop, Complex.cpow_neg,
      div_eq_mul_inv]
  · intro n hn
    refine ⟨⟨n, ?_⟩, rfl⟩
    by_contra hp
    apply hn
    rcases eq_or_ne n 0 with rfl | h0
    · exact LSeries.term_zero _ _
    · rw [LSeries.term_of_ne_zero h0, w137662, ite_eq_right hp, zero_div]

lemma w488407 (p : Nat.Primes) (k : ℕ) :
    w463651 ((p : ℕ) ^ (k + 2)) = (Real.log p : ℂ) := by
  have hnp : ¬ ((p : ℕ) ^ (k + 2)).Prime := Nat.Prime.not_prime_pow (by omega)
  simp [w463651, w137662, hnp, ArithmeticFunction.vonMangoldt_apply_pow,
    ArithmeticFunction.vonMangoldt_apply_prime p.prop]

lemma w019019 {n : ℕ}
    (hn : n ∉ Set.range fun x : Nat.Primes × ℕ => (x.1 : ℕ) ^ (x.2 + 2)) :
    w463651 n = 0 := by
  by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
  · have hnp : ¬ n.Prime := fun hp => by
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at hΛ
      have : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
      exact (Real.log_pos this).ne' hΛ
    simp [w463651, w137662, hΛ, hnp]
  · obtain ⟨p, k, hp, hk, rfl⟩ :=
      (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | w053627
    · simp [w463651, w137662, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · exact absurd ⟨(⟨p, hp⟩, k - 2), by simp only; congr 1; omega⟩ hn

lemma w919019 {y : ℝ} (hy : 1 / 2 < y) :
    LSeriesSummable w463651 y := by
  have hy0 : 0 < y := by linarith
  refine Summable.of_norm ?_
  set g : Nat.Primes × ℕ → ℕ := fun x => (x.1 : ℕ) ^ (x.2 + 2) with hg
  have hginj : Function.Injective g := by
    rintro ⟨p, k⟩ ⟨q, j⟩ h
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj (m := k + 1) (n := j + 1) p.prop q.prop h
    simp only [Prod.mk.injEq]
    exact ⟨Subtype.ext h1, by omega⟩
  refine (hginj.summable_iff fun n hn => ?_).mp ?_
  · rcases eq_or_ne n 0 with rfl | h0
    · simp
    · rw [LSeries.term_of_ne_zero h0, w019019 hn, zero_div, norm_zero]
  set a : Nat.Primes → ℝ := fun p => ‖LSeries.term w137662 ((2 * y : ℝ) : ℂ) p‖
  set r : ℝ := (2 : ℝ) ^ y
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hy0
  have ha : Summable a :=
    (w214346 (by simp; linarith)).norm.comp_injective Subtype.val_injective
  have hb : Summable fun k : ℕ => r⁻¹ ^ k :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
    (ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => by positivity))
  obtain ⟨p, k⟩ := x
  have hp0 : (p : ℕ) ≠ 0 := p.prop.ne_zero
  have w813202 : (p : ℕ) ^ (k + 2) ≠ 0 := pow_ne_zero _ hp0
  have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
  have w463900 : 0 ≤ Real.log (p : ℕ) := Real.log_nonneg (by linarith)
  set q : ℝ := ((p : ℕ) : ℝ) ^ y
  have hq : r ≤ q := Real.rpow_le_rpow (by norm_num) hp2 hy0.le
  have hr0 : 0 < r := by linarith
  simp only [Function.comp, g, a, LSeries.norm_term_eq, ite_eq_right w813202, ite_eq_right hp0,
    w488407, w137662, ite_eq_left p.prop, Complex.ofReal_re, Complex.norm_real,
    Real.norm_of_nonneg w463900]
  have e1 : (((p : ℕ) ^ (k + 2) : ℕ) : ℝ) ^ y = q ^ 2 * q ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_pow_comm (by positivity), ← pow_add, add_comm]
  have e2 : ((p : ℕ) : ℝ) ^ (2 * y) = q ^ 2 := by
    rw [mul_comm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast (by positivity)]
  rw [e1, e2, inv_pow, ← div_eq_mul_inv, div_div]
  have w423175 : 0 < q ^ 2 := by positivity
  exact div_le_div_of_nonneg_left w463900 (mul_pos w423175 (pow_pos hr0 k))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hq k) w423175.le)

theorem w565709 :
    ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h {w : ℂ | 1 / 2 < w.re} ∧
      ∀ w : ℂ, 1 < w.re → ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) =
        -deriv riemannZeta w / riemannZeta w - h w := by
  have habs : LSeries.abscissaOfAbsConv w463651 ≤ (1 / 2 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      w919019 hy
  refine ⟨LSeries w463651, (LSeries_analyticOnNhd _).mono fun w hw => ?_, fun w hw => ?_⟩
  · exact habs.trans_lt (by exact_mod_cast hw)
  · rw [w771607, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw,
      w463651, LSeries_sub (ArithmeticFunction.LSeriesSummable_vonMangoldt hw)
        (w214346 hw)]
    ring

theorem w437925 {w : ℂ} (hw : w ≠ 1) (h0 : riemannZeta w ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => deriv riemannZeta z / riemannZeta z) w := by
  have hζ : AnalyticAt ℂ riemannZeta w :=
    (DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
      isOpen_compl_singleton) w hw
  exact hζ.deriv.div hζ h0

theorem w827226 :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 1 ∧
      ∀ᶠ w in 𝓝[≠] (1 : ℂ), -deriv riemannZeta w / riemannZeta w = 1 / (w - 1) + R w := by
  set Z : ℂ → ℂ := Function.update (fun w => (w - 1) * riemannZeta w) 1 1 with w508491
  have w025614 : ∀ w : ℂ, w ≠ 1 → Z =ᶠ[𝓝 w] fun u => (u - 1) * riemannZeta u := by
    intro w hw
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with u hu
    exact Function.update_of_ne hu _ _
  have hZc : ContinuousAt Z 1 := by
    rw [w508491, continuousAt_update_same]
    exact riemannZeta_residue_one
  have w660618 : AnalyticAt ℂ Z 1 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hZc
    filter_upwards [self_mem_nhdsWithin] with w hw
    refine ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw)).congr_of_eventuallyEq
      (w025614 w hw)
  have w081952 : Z 1 ≠ 0 := by simp [w508491]
  refine ⟨fun w => -(deriv Z w / Z w), (w660618.deriv.div w660618 w081952).neg, ?_⟩
  have hZne : ∀ᶠ w in 𝓝[≠] (1 : ℂ), Z w ≠ 0 :=
    nhdsWithin_le_nhds (hZc.eventually_ne w081952)
  filter_upwards [hZne, self_mem_nhdsWithin] with w w193155 hw
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have w371790 : Z w = (w - 1) * riemannZeta w := (w025614 w hw).eq_of_nhds
  have w175387 : riemannZeta w ≠ 0 := by
    intro h
    rw [w371790, h, mul_zero] at w193155
    exact w193155 rfl
  have hd : deriv Z w = riemannZeta w + (w - 1) * deriv riemannZeta w := by
    rw [(w025614 w hw).deriv_eq]
    have h1 : HasDerivAt (fun u : ℂ => u - 1) 1 w := (hasDerivAt_id w).sub_const 1
    have h2 : HasDerivAt (fun u : ℂ => (u - 1) * riemannZeta u)
        (1 * riemannZeta w + (w - 1) * deriv riemannZeta w) w :=
      h1.mul (differentiableAt_riemannZeta hw).hasDerivAt
    rw [h2.deriv]
    ring
  rw [hd, w371790]
  field_simp
  ring

end w883580
