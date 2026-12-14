module
public import P.M46644

@[expose] public section

namespace w387988.w875162.w457474

open w351061 Real Module Matrix Complex
open scoped Classical

private theorem w022373 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private theorem w747751 (Λ : PeriodPair) (hΛ : w707386 Λ) {ω : ℂ}
    (hω : ω ∈ Λ.lattice) (h0 : ω ≠ 0) : 3 * ‖Λ.ω₁‖ ^ 2 ≤ 4 * ‖ω‖ ^ 2 := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  have h1 := w022373 Λ
  have w147330 : 1 ≤ ‖Λ.ω₂ / Λ.ω₁‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr h1)]
    simpa using hΛ.1
  have w795422 : |(Λ.ω₂ / Λ.ω₁).re| ≤ 1 / 2 := hΛ.2
  set τ := Λ.ω₂ / Λ.ω₁ with hτ
  have hω₂ : Λ.ω₂ = Λ.ω₁ * τ := by rw [hτ]; field_simp
  have hsq : 1 ≤ τ.re ^ 2 + τ.im ^ 2 := by
    have h := Complex.sq_norm τ
    rw [Complex.normSq_apply] at h
    nlinarith
  have w584730 : τ.re ^ 2 ≤ 1 / 4 := by
    have := sq_abs τ.re
    nlinarith [abs_nonneg τ.re]
  have key : 3 ≤ 4 * ((m + n * τ.re) ^ 2 + (n * τ.im) ^ 2) := by
    rcases eq_or_ne n 0 with hn | hn
    · subst hn
      have hm : m ≠ 0 := by rintro rfl; simp at h0
      have h' : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      push_cast
      nlinarith [sq_abs (m : ℝ), mul_le_mul h' h' zero_le_one (abs_nonneg (m : ℝ))]
    · have h' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
      nlinarith [sq_nonneg ((m : ℝ) + n * τ.re), sq_nonneg τ.im]
  have w354342 : (m : ℂ) * Λ.ω₁ + n * Λ.ω₂ = Λ.ω₁ * (m + n * τ) := by rw [hω₂]; ring
  have hw : ‖(m : ℂ) + n * τ‖ ^ 2 = (m + n * τ.re) ^ 2 + (n * τ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [w354342, norm_mul, mul_pow, hw]
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg ‖Λ.ω₁‖)]

private theorem w742510 (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) :
    w030968 Λ (w022217 p) = Λ.ω₁ / p := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp [w030968, w022217, ZMod.val_one]

private theorem w995256 (Λ : PeriodPair) :
    Summable fun ω : Λ.lattice => ‖(ω : ℂ)‖⁻¹ ^ 4 := by
  have h := ZLattice.summable_norm_zpow Λ.lattice (-4) (by rw [PeriodPair.finrank_lattice]; norm_num)
  refine h.congr fun ω => ?_
  simp [_root_.zpow_neg, inv_pow]

private theorem w126336 (Λ : PeriodPair) (hΛ : w707386 Λ) (hL : w925277) :
    ∑' ω : Λ.lattice, ‖(ω : ℂ)‖⁻¹ ^ 4 ≤ 30 / ‖Λ.ω₁‖ ^ 4 := by
  have h := (hL Λ hΛ).2 1 le_rfl
  let e : (Fin 2 → ℤ) ≃ Λ.lattice := (finTwoArrowEquiv ℤ).trans Λ.latticeEquivProd.symm.toEquiv
  have hf : (fun v : Fin 2 → ℤ =>
      if (1 : ℝ) ≤ ‖v‖ then ‖(v 0 : ℂ) * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) =
      fun v => ‖((e v : Λ.lattice) : ℂ)‖⁻¹ ^ 4 := by
    funext v
    have w000881 : ((e v : Λ.lattice) : ℂ) = (v 0 : ℂ) * Λ.ω₁ + v 1 * Λ.ω₂ := by
      simp [e, PeriodPair.latticeEquiv_symm_apply]
    rw [w000881]
    split_ifs with w573381
    · rfl
    · have w961853 : v = 0 := by
        by_contra w713276
        apply w573381
        obtain ⟨i, hi⟩ := Function.ne_iff.mp w713276
        calc (1 : ℝ) ≤ ‖v i‖ := by
              rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hi
          _ ≤ ‖v‖ := norm_le_pi_norm v i
      subst w961853
      simp
  rw [hf, Equiv.tsum_eq e (fun ω : Λ.lattice => ‖(ω : ℂ)‖⁻¹ ^ 4)] at h
  simpa using h

theorem w142440 : w378171 := by
  intro hL hD p _ Λ hp hΛ
  have h1 := w022373 Λ
  have ha : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr h1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w435719 : (10 : ℝ) ^ 8 ≤ p := by exact_mod_cast hp
  rw [w396804, Finset.sum_singleton, w742510]
  set z : ℂ := Λ.ω₁ / p with hz
  have w815141 : ‖z‖ = ‖Λ.ω₁‖ / p := by simp [hz]
  have w965006 : ∀ ω ∈ Λ.lattice, ω ≠ 0 → 2 * ‖z‖ ≤ ‖ω‖ := by
    intro ω hω h0
    have h3 := w747751 Λ hΛ hω h0
    have hab : ‖Λ.ω₁‖ ≤ 2 * ‖ω‖ := by
      by_contra hc'
      have hc := not_le.mp hc'
      nlinarith [norm_nonneg ω, mul_pos (sub_pos.mpr hc) (by linarith [norm_nonneg ω] : (0 : ℝ) < ‖Λ.ω₁‖ + 2 * ‖ω‖)]
    rw [w815141, ← mul_div_assoc, div_le_iff₀ hp0]
    nlinarith [norm_nonneg ω]
  have w333658 : z ≠ 0 := div_ne_zero h1 (by exact_mod_cast hp0.ne')
  have w811480 : z ∉ Λ.lattice := by
    intro w172296
    have := w965006 z w172296 w333658
    have : ‖z‖ ≤ 0 := by linarith
    exact w333658 (norm_le_zero_iff.mp this)
  have hS := hD Λ z w811480
  rw [← hS.tsum_eq, hS.summable.tsum_eq_add_tsum_ite 0]
  set R := ∑' ω : Λ.lattice, if ω = 0 then 0 else 6 / (z - ω) ^ 4 with hR
  have w167635 : ∀ ω : Λ.lattice,
      ‖(if ω = 0 then 0 else 6 / (z - ω) ^ 4 : ℂ)‖ ≤ 96 * ‖(ω : ℂ)‖⁻¹ ^ 4 := by
    intro ω
    split_ifs with h0
    · simp only [norm_zero]; positivity
    · have w038838 : (ω : ℂ) ≠ 0 := by simpa using h0
      have hf := w965006 ω ω.2 w038838
      have hb : 0 < ‖(ω : ℂ)‖ := norm_pos_iff.mpr w038838
      have hd : ‖(ω : ℂ)‖ / 2 ≤ ‖z -    ω‖ := by
        have := norm_sub_norm_le (ω     : ℂ) z
        rw [norm_sub_rev] at this
        linarith
      rw [norm_div, norm_pow, inv_pow,  show ‖(6 : ℂ)‖ = 6 by norm_num]
      calc 6 / ‖z - ω‖ ^ 4 ≤ 6 / (‖(ω   : ℂ)‖ / 2) ^ 4 := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            exact pow_le_pow_left₀ (by  positivity) hd 4
        _ = 96 * (‖(ω : ℂ)‖ ^ 4)⁻¹ :=   by field_simp; norm_num
  have hT := w995256 Λ
  have hsum : Summable fun ω : Λ.lattice => ‖(if ω = 0 then 0 else 6 / (z - ω) ^ 4 : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) w167635 (hT.mul_left 96)
  have w551013 : ‖R‖ ≤ 96 * (30 / ‖Λ.ω₁‖ ^ 4) := by
    calc ‖R‖ ≤ ∑' ω : Λ.lattice, ‖(if ω = 0 then 0 else 6 / (z - ω) ^ 4 : ℂ)‖ :=
          norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' ω : Λ.lattice, 96 * ‖(ω : ℂ)‖⁻¹ ^ 4 := hsum.tsum_le_tsum w167635 (hT.mul_left 96)
      _ = 96 * ∑' ω : Λ.lattice, ‖(ω : ℂ)‖⁻¹ ^ 4 := tsum_mul_left
      _ ≤ 96 * (30 / ‖Λ.ω₁‖ ^ 4) := by
          gcongr
          exact w126336 Λ hΛ hL
  have w286940 : ‖(6 / (z - ((0 : Λ.lattice) : ℂ)) ^ 4 : ℂ)‖ = 6 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by
    simp only [ZeroMemClass.coe_zero, sub_zero, norm_div, norm_pow, w815141]
    rw [show ‖(6 : ℂ)‖ = 6 by norm_num]
    field_simp
  have w631905 := norm_sub_le (6 / (z - ((0 : Λ.lattice) : ℂ)) ^ 4 + R) R
  rw [add_sub_cancel_right, w286940] at w631905
  have w431311 : (2880 : ℝ) ≤ (p : ℝ) ^ 4 :=
    le_trans (by norm_num) (le_trans w435719 (le_self_pow₀ (by linarith) (by norm_num)))
  have hA : 0 < ‖Λ.ω₁‖ ^ 4 := by positivity
  have hfin : 5 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 + 96 * (30 / ‖Λ.ω₁‖ ^ 4) ≤ 6 * (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by
    rw [mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right hA]
    linarith
  linarith

end w387988.w875162.w457474
