module

public import P.M85071
public import P.M80473
public import P.M70207
public import P.M30337
public import P.M42210

@[expose] public section

namespace w920300.w124839

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem w156273 {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ β : ℝ} {R : ℕ} (τ : G)
    (hu0 : 1 ≤ u0) (w647932 : 0 < Δ) (w289730 : Δ ≤ 1 / 4) (hβ : 0 < β) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (hM1 : 1 ≤ w089582 u0 T)
    (h : ℕ → ℝ → ℝ) (c w499190 : ℕ → ℝ) (hc0 : ∀ r : ℕ, 0 ≤ c r)
    (w844297 : ∀ r : ℕ, Measurable (h r)) (w767044 : ∀ r u, 0 ≤ h r u ∧ h r u ≤ w499190 r)
    (w136683 : ∀ (r : ℕ) (u : ℝ), u ∉ Set.Ico ((r : ℝ) * Δ) ((r : ℝ) * Δ + Δ) → h r u = 0)
    (w527667 : ∀ r : ℕ, eVariationOn (h r) Set.univ ≤ ENNReal.ofReal (4 * w499190 r))
    (w264211 : ∀ r : ℕ, w499190 r * Δ / 8 ≤ ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u)
    (w007098 : ∀ r : ℕ, ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ,
      |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ| ≤
        64 * β / Δ * ∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v)
    (hc : ∀ r : ℕ, r < R → c r * (∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u) =
      ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) :
    Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) ∧ BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ∧
      (∀ u, u ∉ Set.Icc 0 T → ∑ r ∈ Finset.range R, c r * h r u = 0) ∧
      (∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u ∧ ∑ r ∈ Finset.range R, c r * h r u ≤ 16) ∧
      ∫ u in (0 : ℝ)..T, (∑ r ∈ Finset.range R, c r * h r u) ^ 2 ≤ 512 * u0 ∧
      (∀ t, ‖w857576 T (fun u => ∑ r ∈ Finset.range R, c r * h r u - w211789 γ ψ u0 T Δ R τ u) t‖ ≤ 128 * (1 / Δ) * w089582 u0 T * β) ∧
      (∀ t, t ≠ 0 → ‖w857576 T (fun u => ∑ r ∈ Finset.range R, c r * h r u - w211789 γ ψ u0 T Δ R τ u) t‖ ≤ 208 * (1 / Δ) * w089582 u0 T / |t|) := by
  have w508389 : Δ ≤ 1 := by linarith
  have w626752 : 0 < u0 := by linarith
  have w404670 : 0 ≤ T := le_trans (by positivity) hRT
  obtain ⟨htm, w802162, hto, w266924⟩ := w533627 hψ (γ := γ) w626752 w404670 τ
  have w733641 : ∀ r : ℕ, (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := fun r => by nlinarith
  have w331357 : ∀ r : ℕ, ((r : ℝ) + 1) * Δ = (r : ℝ) * Δ + Δ := fun r => by ring
  have w761239 : ∀ u, |target γ ψ u0 T τ u| ≤ 2 := fun u => by
    rw [abs_of_nonneg (w802162 u).1]
    have h1 := (w802162 u).2
    have h2 : u0 / (u0 + max u 0) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [le_max_right u 0]
    linarith
  have w299284 : ∀ a b, IntervalIntegrable (target γ ψ u0 T τ) volume a b :=
    w914678 htm w761239
  have w388029 : ∀ r : ℕ, 0 ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u :=
    fun r => intervalIntegral.integral_nonneg (w733641 r) (fun u _ => (w802162 u).1)
  have w571209 : ∀ r : ℕ, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * (u0 / (u0 + r * Δ)) * Δ := by
    intro r
    calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * (u0 / (u0 + r * Δ)) := by
          refine intervalIntegral.integral_mono_on (w733641 r) (w299284 _ _) intervalIntegrable_const ?_
          intro u hu
          refine (w802162 u).2.trans ?_
          have h0 : (0 : ℝ) ≤ r * Δ := by positivity
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : u0 / (u0 + max u 0) ≤ u0 / (u0 + r * Δ) :=
            div_le_div_of_nonneg_left w626752.le (by positivity) (by linarith)
          linarith
      _ = 2 * (u0 / (u0 + r * Δ)) * Δ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have w961052 : ∀ r : ℕ, u0 / (u0 + r * Δ) ≤ 1 := fun r => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ r * Δ := by positivity
    linarith
  have w664804 : ∀ r : ℕ, 0 ≤ u0 / (u0 + r * Δ) := fun r => by positivity
  have w310528 : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * w089582 u0 T := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := target γ ψ u0 T τ)
      (μ := volume) (a := fun k : ℕ => (k : ℝ) * Δ) (n := R) (fun k _ => w299284 _ _)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at hsum
    rw [hsum]
    refine le_trans ?_ w266924
    exact intervalIntegral.integral_mono_interval le_rfl (by positivity) hRT
      (Filter.Eventually.of_forall fun u => (w802162 u).1) (w299284 _ _)
  have w005232 : ∀ r : ℕ, r < R → c r * w499190 r ≤ 16 * (u0 / (u0 + r * Δ)) := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (w264211 r) (hc0 r)
    rw [hc r hr] at h1
    have h2 := w571209 r
    have h3 : c r * w499190 r * Δ ≤ 16 * (u0 / (u0 + r * Δ)) * Δ := by nlinarith
    exact le_of_mul_le_mul_right h3 w647932
  have w754823 : ∀ r : ℕ, r < R → c r * w499190 r * Δ ≤
      8 * ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (w264211 r) (hc0 r)
    rw [hc r hr] at h1
    nlinarith
  have hch : ∀ r : ℕ, r < R → ∀ u, 0 ≤ c r * h r u ∧ c r * h r u ≤ 16 * (u0 / (u0 + r * Δ)) :=
    fun r hr u => ⟨mul_nonneg (hc0 r) (w767044 r u).1,
      (mul_le_mul_of_nonneg_left (w767044 r u).2 (hc0 r)).trans (w005232 r hr)⟩
  have w936847 : ∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u := fun u =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hc0 r) (w767044 r u).1
  have w183940 : ∀ u, 0 ≤ u → u < (R : ℝ) * Δ →
      ∃ r, r < R ∧ (r : ℝ) * Δ ≤ u ∧ u < (r : ℝ) * Δ + Δ := by
    intro u hu0 w020529
    refine ⟨⌊u / Δ⌋₊, ?_, ?_, ?_⟩
    · exact (Nat.floor_lt (by positivity)).2 ((div_lt_iff₀ w647932).2 w020529)
    · exact (le_div_iff₀ w647932).1 (Nat.floor_le (by positivity))
    · have := Nat.lt_floor_add_one (u / Δ)
      rw [div_lt_iff₀ w647932] at this
      linarith
  have w730076 : ∀ u, ∑ r ∈ Finset.range R, c r * h r u ≤ 16 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := w183940 u hu.1 hu.2
      rw [w262723 w647932 hr h c w136683 h1 h2]
      linarith [(hch r hr u).2, w961052 r]
    · rw [w063249 w647932 h c w136683 (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have w727759 : ∀ u, (R : ℝ) * Δ ≤ u → ∑ r ∈ Finset.range R, c r * h r u = 0 := fun u hu =>
    w063249 w647932 h c w136683 (Or.inr hu)
  have w115941 : Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) :=
    Finset.measurable_sum _ fun r _ => measurable_const.mul (w844297 r)
  have w785883 : ∀ u, |∑ r ∈ Finset.range R, c r * h r u| ≤ 16 := fun u => by
    rw [abs_of_nonneg (w936847 u)]
    exact w730076 u
  have w263160 : ∀ u, |w211789 γ ψ u0 T Δ R τ u| ≤ 2 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := w183940 u hu.1 hu.2
      rw [w197536 w647932 hr τ h1 (by rw [w331357]; exact h2)]
      rw [abs_of_nonneg (div_nonneg (w388029 r) w647932.le), div_le_iff₀ w647932]
      nlinarith [w571209 r, w961052 r]
    · rw [w381067 w647932 τ (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have w898539 : Measurable (w211789 γ ψ u0 T Δ R τ) := by
    unfold w211789
    refine Finset.measurable_sum _ fun r _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_Ici.inter measurableSet_Iio)
  have w599514 : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ≤
      ENNReal.ofReal (64 * (1 / Δ) * w089582 u0 T) := by
    refine (w970332 _ _ _).trans ?_
    calc ∑ r ∈ Finset.range R, eVariationOn (fun u => c r * h r u) (Set.Icc 0 T)
        ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (32 / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          refine Finset.sum_le_sum fun r hrR => ?_
          refine (w194040 _ _ _).trans ?_
          refine le_trans (b := ENNReal.ofReal |c r| * ENNReal.ofReal (4 * w499190 r)) (by
            gcongr
            exact (eVariationOn.mono _ (Set.subset_univ _)).trans (w527667 r)) ?_
          rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (hc0 r)]
          apply ENNReal.ofReal_le_ofReal
          rw [div_mul_eq_mul_div, le_div_iff₀ w647932]
          nlinarith [w754823 r (Finset.mem_range.1 hrR)]
      _ = ENNReal.ofReal (32 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by positivity) (w388029 r)),
            Finset.mul_sum]
      _ ≤ ENNReal.ofReal (64 * (1 / Δ) * w089582 u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 32 / Δ * (2 * w089582 u0 T) ≤ 64 * (1 / Δ) * w089582 u0 T :=
            le_of_eq (by ring)
          exact le_trans (mul_le_mul_of_nonneg_left w310528 (by positivity)) this
  have w970961 : eVariationOn (w211789 γ ψ u0 T Δ R τ) (Set.Icc 0 T) ≤
      ENNReal.ofReal (4 * (1 / Δ) * w089582 u0 T) := by
    unfold w211789
    refine (w970332 _ _ _).trans ?_
    calc _ ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (2 *
            ((∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) / Δ)) :=
          Finset.sum_le_sum fun r _ => w018213 (div_nonneg (w388029 r) w647932.le) (w733641 r)
      _ = ENNReal.ofReal (2 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by norm_num)
            (div_nonneg (w388029 r) w647932.le)), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
      _ ≤ ENNReal.ofReal (4 * (1 / Δ) * w089582 u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 2 / Δ * (2 * w089582 u0 T) = 4 * (1 / Δ) * w089582 u0 T := by ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left w310528 (by positivity)
  have w598723 : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top w599514
  refine ⟨w115941, w598723, ?_, fun u => ⟨w936847 u, w730076 u⟩, ?_, ?_, ?_⟩
  · intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · exact w063249 w647932 h c w136683 (Or.inl hu)
    · exact w727759 u (by linarith)
  ·
    have hsq : ∀ a b, IntervalIntegrable (fun u => (∑ r ∈ Finset.range R, c r * h r u) ^ 2) volume a b :=
      w914678 (w115941.pow_const 2) (K := 256) fun u => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [w936847 u, w730076 u]
    rw [w181754 w647932 hRT hsq (fun u hu _ => by rw [w727759 u hu]; norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          (∑ r ∈ Finset.range R, c r * h r u) ^ 2
        ≤ ∑ r ∈ Finset.range R, 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [w611427 (w733641 r) (g' := fun u => (c r * h r u) ^ 2) (fun u hu => by
            simp only
            rw [w262723 w647932 (Finset.mem_range.1 hr) h c w136683 hu.1.le (by rw [← w331357]; exact hu.2)])]
          calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (16 * (u0 / (u0 + r * Δ))) ^ 2 := by
                refine intervalIntegral.integral_mono_on (w733641 r) ?_ intervalIntegrable_const ?_
                · exact w914678 ((measurable_const.mul (w844297 r)).pow_const 2)
                    (K := (16 * (u0 / (u0 + r * Δ))) ^ 2) (fun u => by
                      rw [abs_of_nonneg (sq_nonneg _)]
                      exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                        (hch r (Finset.mem_range.1 hr) u).2 2) _ _
                · intro u _
                  exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                    (hch r (Finset.mem_range.1 hr) u).2 2
            _ = 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                ring
      _ = 256 * ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 256 * (Δ + u0) := by
          gcongr
          exact w002502 w626752 w647932 R
      _ ≤ 512 * u0 := by linarith
  ·
    intro t
    have w166597 : ∀ a b, IntervalIntegrable (fun u => ∑ r ∈ Finset.range R, c r * h r u - w211789 γ ψ u0 T Δ R τ u) volume a b :=
      w914678 (w115941.sub w898539) (K := 18) fun u => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (w211789 γ ψ u0 T Δ R τ u)
        linarith [w785883 u, w263160 u]
    refine (w716975 w404670 (w166597 0 T) t).trans ?_
    have w019322 : ∀ a b, IntervalIntegrable (fun u => |∑ r ∈ Finset.range R, c r * h r u -
        w211789 γ ψ u0 T Δ R τ u|) volume a b := fun a b => (w166597 a b).abs
    rw [w181754 w647932 hRT w019322 (fun u hu _ => by
      rw [w727759 u hu, w381067 w647932 τ (Or.inr hu)]
      norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          |∑ r ∈ Finset.range R, c r * h r u - w211789 γ ψ u0 T Δ R τ u|
        ≤ ∑ r ∈ Finset.range R, 64 * β / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' := Finset.mem_range.1 hr
          rw [w611427 (w733641 r) (g' := fun u => c r *
              |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ|) (fun u hu => by
            simp only
            rw [w262723 w647932 hr' h c w136683 hu.1.le (by rw [← w331357]; exact hu.2),
              w197536 w647932 hr' τ hu.1.le hu.2, ← hc r hr', ← abs_of_nonneg (hc0 r), ← abs_mul,
              abs_of_nonneg (hc0 r)]
            congr 1
            ring)]
          rw [intervalIntegral.integral_const_mul, ← hc r hr', w331357]
          have := mul_le_mul_of_nonneg_left (w007098 r) (hc0 r)
          linarith
      _ = 64 * β / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * β / Δ * (2 * w089582 u0 T) := by gcongr
      _ = 128 * (1 / Δ) * w089582 u0 T * β := by ring
  ·
    intro t ht
    have w157702 : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - w211789 γ ψ u0 T Δ R τ u) (Set.Icc 0 T) ≤ ENNReal.ofReal (68 * (1 / Δ) * w089582 u0 T) := by
      refine (w848930 _ _ _).trans ?_
      refine (add_le_add w599514 w970961).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith
    have hbv : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - w211789 γ ψ u0 T Δ R τ u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top w157702
    have w440709 : ∀ u ∈ Set.Icc 0 T, |∑ r ∈ Finset.range R, c r * h r u - w211789 γ ψ u0 T Δ R τ u| ≤ 18 :=
      fun u _ => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (w211789 γ ψ u0 T Δ R τ u)
        linarith [w785883 u, w263160 u]
    refine (w759553 w404670 (w115941.sub w898539) hbv w440709 ht).trans ?_
    have w012822 : (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - w211789 γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal ≤ 68 * (1 / Δ) * w089582 u0 T :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) w157702
    have hmM : 1 ≤ (1 / Δ) * w089582 u0 T := by
      have : 1 ≤ 1 / Δ := by rw [le_div_iff₀ w647932]; linarith
      nlinarith
    rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
    have e1 : 208 * (1 / Δ) * w089582 u0 T = 208 * ((1 / Δ) * w089582 u0 T) := by ring
    have e2 : 68 * (1 / Δ) * w089582 u0 T = 68 * ((1 / Δ) * w089582 u0 T) := by ring
    rw [e1]
    rw [e2] at w012822
    show 2 * (2 * 18 + (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - w211789 γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal) ≤ 208 * ((1 / Δ) * w089582 u0 T)
    linarith

end w920300.w124839
