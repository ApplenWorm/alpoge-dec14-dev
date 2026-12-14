module
public import P.M31977

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

theorem w087181 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : w243343 A) (hF : w344625)
    (w460165 : w278603) (w467514 : w852242) (hR : w475640) (hB : w895455) : w431137 (w541713 A) := by
  intro n d t F _ _ hd σ α hind q hq
  obtain ⟨hα0, w066438⟩ := hB.1 F n α
  have w420040 : 1 ≤ w802410 α := by linarith
  have w094685 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have w480655 : (0 : ℝ) < |(q : ℝ)| := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have w209454 : ∀ i, 0 ≤ w155093 ((q : ℝ) * σ (α i)) := fun i => abs_nonneg _
  have w034449 : 0 ≤ ∏ i, w155093 ((q : ℝ) * σ (α i)) := Finset.prod_nonneg fun i _ => w209454 i
  have w273856 : 1 ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) := Real.one_le_rpow w094685 (by positivity)
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w307765 : (0 : ℝ) ≤ A (n + 1) (n + 1) d (2 * t + 1) := Nat.cast_nonneg _
  have hcast : (w541713 A n d t : ℝ) = (1 + d) + n * d * (3 + d + (((n : ℝ) + 1) +
      A (n + 1) (n + 1) d (2 * t + 1) + d * (n + 2 + A (n + 1) (n + 1) d (2 * t + 1)))) := by
    simp only [w541713]; push_cast; ring
  rw [hcast]
  set w322289 : ℝ := (A (n + 1) (n + 1) d (2 * t + 1) : ℝ) with w669174
  set w708367 : ℝ := ((n : ℝ) + 1) + w322289 + d * (n + 2 + w322289) with hBc
  have w807650 : 0 ≤ w708367 := by positivity
  set c : ℝ := (d : ℝ) * (3 + d + w708367) with hc
  have hc0 : 0 ≤ c := by positivity
  by_cases hP : Real.exp (-((1 + (d : ℝ)) * w802410 α)) ≤
      |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, w155093 ((q : ℝ) * σ (α i))
  · refine le_trans (Real.exp_le_exp.mpr ?_) hP
    have : 0 ≤ (n : ℝ) * c * w802410 α := by positivity
    linarith
  push_neg at hP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hP
    have : Real.exp (-((1 + (d : ℝ)) * w802410 α)) ≤ 1 := by
      have : 0 ≤ (1 + (d : ℝ)) * w802410 α := by positivity
      exact Real.exp_le_one_iff.mpr (by linarith)
    linarith
  obtain ⟨w745081, w221960, w728137⟩ := hF F n α σ q
  have w046396 := w460165 F n α σ q hq
  rw [hd] at w046396
  set x := w607825 σ α q with w099048
  have hx0 : x 0 = q := by simp [w099048, w607825]
  have w288221 : x ≠ 0 := fun h => hq (by rw [← hx0, h]; rfl)
  have w941918 : 1 ≤ w646365 x := hB.2 _ x w288221
  have w255491 : |(q : ℝ)| ≤ w646365 x := by
    have := le_ciSup (Set.finite_range fun i => |((x i : ℤ) : ℝ)|).bddAbove 0
    simpa [w646365, hx0] using this
  set E : ℝ := 2 * Real.exp ((d : ℝ) * w819823 α) with hE
  have w400209 : 1 ≤ E := by
    have : 1 ≤ Real.exp ((d : ℝ) * w819823 α) := Real.one_le_exp (by positivity)
    linarith
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have w138262 : Real.log E ≤ (1 + d) * w802410 α := by
    rw [hE, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have : (d : ℝ) * w819823 α ≤ d * w802410 α := mul_le_mul_of_nonneg_left (by linarith) w579870
    linarith
  have w171636 : 0 ≤ Real.log E := Real.log_nonneg w400209
  set e2 : ℝ := 1 / (((2 * t + 1 : ℕ) : ℝ) + 1) with w441559
  have w855628 : e2 = (1 / ((t : ℝ) + 1)) / 2 := by rw [w441559]; push_cast; field_simp; ring
  have w904120 : 0 ≤ e2 := by positivity
  have w647901 : |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, w155093 ((q : ℝ) * σ (α i)) ≤ E ^ (-e2) := by
    refine hP.le.trans ?_
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have : Real.log E * e2 ≤ Real.log E := by
      have : e2 ≤ 1 := by rw [w855628]; linarith
      exact mul_le_of_le_one_right w171636 this
    have h3 : Real.log E * (-e2) = -(Real.log E * e2) := by ring
    rw [h3]; linarith
  have w827053 : ∏ i : Fin (n + 1), ‖∑ j : Fin (n + 1), (Complex.ofRealHom.comp σ) (w437047 α (id i) j) *
      (x j : ℂ)‖ ≤ w646365 x ^ (-e2) := by
    rw [w728137]
    have hsplit : |(q : ℝ)| * ∏ i, w155093 ((q : ℝ) * σ (α i)) =
        |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, w155093 ((q : ℝ) * σ (α i))) := by
      rw [← mul_assoc, ← Real.rpow_add w480655]; simp
    rw [hsplit]
    have w670618 : (E * |(q : ℝ)|) ^ (-e2) = E ^ (-e2) * |(q : ℝ)| ^ (-e2) :=
      Real.mul_rpow (by linarith) (by linarith)
    calc |(q : ℝ)| ^ (-(1 / ((t : ℝ) + 1))) *
          (|(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, w155093 ((q : ℝ) * σ (α i)))
        ≤ |(q : ℝ)| ^ (-e2) * E ^ (-e2) := by
          apply mul_le_mul _ w647901 (by positivity) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le w094685 (by rw [w855628]; linarith)
      _ = (E * |(q : ℝ)|) ^ (-e2) := by rw [w670618]; ring
      _ ≤ w646365 x ^ (-e2) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) w046396 (by linarith)
  have w142431 : Real.log |(q : ℝ)| ≤ w708367 * w802410 α := by
    have w412445 : Real.log |(q : ℝ)| ≤ Real.log (w646365 x) := Real.log_le_log w480655 w255491
    have w261472 : w322289 * w682728 (w437047 α) ≤ w322289 * w802410 α := mul_le_mul_of_nonneg_left w221960 w307765
    by_cases w619423 : w322289 * w682728 (w437047 α) < Real.log (w646365 x)
    · obtain ⟨y, hy0, hyx, w791214⟩ :=
        hQ (n + 1) (n + 1) d (2 * t + 1) (by omega) F hd (Complex.ofRealHom.comp σ) (w437047 α) id
          w745081 x w288221 w827053 w619423
      have hrel := hR F n α σ hind q hq y hy0 hyx
      rw [hd] at hrel
      have hy1 : 1 ≤ w646365 y := hB.2 _ y hy0
      have hln : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have w546060 : Real.log (((n : ℝ) + 1) * w646365 y) = Real.log ((n : ℝ) + 1) + Real.log (w646365 y) :=
        Real.log_mul (by positivity) (by linarith)
      rw [w546060] at hrel
      have w450630 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * w802410 α := le_mul_of_one_le_right (by positivity) w420040
      have hyh : Real.log (w646365 y) ≤ w322289 * w802410 α := w791214.trans w261472
      have hinner : w819823 α + (Real.log ((n : ℝ) + 1) + Real.log (w646365 y)) ≤
          (n + 2 + w322289) * w802410 α := by linarith
      have := mul_le_mul_of_nonneg_left hinner w579870
      rw [hBc]; linarith
    · push_neg at w619423
      have w877104 : 0 ≤ (d : ℝ) * (n + 2 + w322289) := by positivity
      have w290141 : w322289 ≤ w708367 := by rw [hBc]; linarith
      have : w322289 * w802410 α ≤ w708367 * w802410 α := mul_le_mul_of_nonneg_right w290141 (by linarith)
      linarith
  have hfac : ∀ i, Real.exp (-(c * w802410 α)) ≤ w155093 ((q : ℝ) * σ (α i)) := by
    intro i
    have hl := w467514 F n α σ hind q hq i
    rw [hd] at hl
    refine le_trans (Real.exp_le_exp.mpr ?_) hl
    have w951793 : Real.log (2 * w646365 x) ≤ Real.log 2 + Real.log E + Real.log |(q : ℝ)| := by
      rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) (by linarith)
    have w660186 : w819823 α + Real.log (2 * w646365 x) ≤ (3 + d + w708367) * w802410 α := by linarith
    have := mul_le_mul_of_nonneg_left w660186 w579870
    rw [hc]; linarith
  have w453650 : Real.exp (-((n : ℝ) * c * w802410 α)) ≤ ∏ i, w155093 ((q : ℝ) * σ (α i)) := by
    calc Real.exp (-((n : ℝ) * c * w802410 α)) = ∏ _i : Fin n, Real.exp (-(c * w802410 α)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, Real.exp_eq_exp]
          ring
      _ ≤ ∏ i, w155093 ((q : ℝ) * σ (α i)) := by
          gcongr with i
          exact hfac i
  have w471838 : Real.exp (-(((1 + (d : ℝ)) + n * c) * w802410 α)) ≤ Real.exp (-((n : ℝ) * c * w802410 α)) := by
    apply Real.exp_le_exp.mpr
    have : 0 ≤ (1 + (d : ℝ)) * w802410 α := by positivity
    linarith
  calc Real.exp (-(((1 + (d : ℝ)) + n * d * (3 + d + w708367)) * w802410 α))
      = Real.exp (-(((1 + (d : ℝ)) + n * c) * w802410 α)) := by rw [hc, Real.exp_eq_exp]; ring
    _ ≤ ∏ i, w155093 ((q : ℝ) * σ (α i)) := w471838.trans w453650
    _ ≤ |(q : ℝ)| ^ (1 + 1 / ((t : ℝ) + 1)) * ∏ i, w155093 ((q : ℝ) * σ (α i)) :=
        le_mul_of_one_le_left w034449 w273856

end w439130.v447140.v804606
