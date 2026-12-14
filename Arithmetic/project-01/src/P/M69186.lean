import Mathlib
import P.M16618

set_option autoImplicit false
namespace w230523

private theorem w325427 (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hz : ∀ j : ℤ, F j = 0) (S : Finset ℤ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ z, F z = (∏ j ∈ S, (z - j)) * G z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨F, hF, fun z => by simp⟩
  | insert a S ha ih =>
    obtain ⟨G, hG, hFG⟩ := ih
    have hPa : (∏ j ∈ S, ((a : ℂ) - j)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j hj h
      apply ha
      have h' : (a : ℂ) = j := sub_eq_zero.mp h
      have h'' : a = j := by exact_mod_cast h'
      exact h'' ▸ hj
    have w292498 : G a = 0 := by
      have h := hFG a
      rw [hz a] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hPa
    refine ⟨dslope G a, ?_, fun z => ?_⟩
    · intro z
      have hd : DifferentiableOn ℂ (dslope G (a : ℂ)) Set.univ :=
        (Complex.differentiableOn_dslope Filter.univ_mem).mpr hG.differentiableOn
      exact (hd z (Set.mem_univ z)).differentiableAt Filter.univ_mem
    · have h := sub_smul_dslope_of_zero w292498 z
      rw [smul_eq_mul] at h
      rw [Finset.prod_insert ha, hFG z, ← h]
      ring

private theorem w695032 (r : ℕ) (s : ℝ) (hs : 0 < s) (hr : (r : ℝ) * s ≤ 1 / 60)
    (hr' : 1 / (60 * s) < r + 1) :
    Real.exp (Real.pi * (5 * r) ^ 2 * s / 2) * (1 / 2) ^ (2 * r + 1) ≤ Real.exp (-1 / (90 * s)) := by
  have h2 : ((1 : ℝ) / 2) ^ (2 * r + 1) = Real.exp (-((2 * r + 1 : ℕ) : ℝ) * Real.log 2) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    simp [one_div, inv_pow]
  rw [h2, ← Real.exp_add, Real.exp_le_exp]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hpi := Real.pi_lt_d2
  have hl := Real.log_two_gt_d9
  have hq : Real.pi * (r : ℝ) ^ 2 * s ≤ 3.15 * r / 60 := by
    have h1 : Real.pi * r * (r * s) ≤ Real.pi * r * (1 / 60) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    have h3 : Real.pi * r ≤ 3.15 * r := mul_le_mul_of_nonneg_right hpi.le hr0
    nlinarith
  have hinv : 1 / (90 * s) = 2 / 3 * (1 / (60 * s)) := by field_simp; ring
  have hc : (((2 * r + 1 : ℕ) : ℝ)) = 2 * r + 1 := by push_cast; ring
  rw [hc, neg_div, hinv]
  nlinarith

theorem w146316 : v011509 := by
  intro F β s hs hF hbound hz t w846707 w038255
  have hβ : 0 ≤ β := by
    have h := hbound 0
    rw [show ((0 : ℂ)) = ((0 : ℤ) : ℂ) by simp, hz 0] at h
    simp at h
    exact h
  have w400209 : 1 ≤ Real.exp (Real.pi * t ^ 2 * s / 2) := Real.one_le_exp (by positivity)
  set r : ℕ := ⌊1 / (60 * s)⌋₊
  have w858070 : (r : ℝ) ≤ 1 / (60 * s) := Nat.floor_le (by positivity)
  have w581739 : 1 / (60 * s) < r + 1 := Nat.lt_floor_add_one _
  have hrs : (r : ℝ) * s ≤ 1 / 60 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 60 * s)] at w858070
    linarith
  have w147913 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have w303042 : 0 ≤ 3 * β * Real.exp (-1 / (90 * s)) * Real.exp (Real.pi * t ^ 2 * s / 2) := by positivity
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  ·
    rw [hr0, Nat.cast_zero, zero_add] at w581739
    have hb := hbound t
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hb
    have h1 : -1 ≤ -1 / (90 * s) := by
      have hinv : 1 / (90 * s) = 2 / 3 * (1 / (60 * s)) := by field_simp; ring
      rw [neg_div, neg_le_neg_iff, hinv]; linarith
    have he := Real.exp_le_exp.mpr h1
    have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h4 := Real.exp_one_lt_d9
    have h5 := Real.exp_pos (-1)
    have w911673 : 1 ≤ 3 * Real.exp (-1 / (90 * s)) := by nlinarith
    have h7 : 0 ≤ β * Real.exp (Real.pi * t ^ 2 * s / 2) := by positivity
    calc ‖F t‖ ≤ β * Real.exp (Real.pi * t ^ 2 * s / 2) := hb
      _ ≤ 3 * Real.exp (-1 / (90 * s)) * (β * Real.exp (Real.pi * t ^ 2 * s / 2)) :=
        le_mul_of_one_le_left h7 w911673
      _ = 3 * β * Real.exp (-1 / (90 * s)) * Real.exp (Real.pi * t ^ 2 * s / 2) := by ring
  ·
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
    obtain ⟨G, hG, hFG⟩ := w325427 F hF hz (Finset.Icc (-(r : ℤ)) r)
    have hcard : (Finset.Icc (-(r : ℤ)) r).card = 2 * r + 1 := by rw [Int.card_Icc]; omega
    have hj : ∀ j ∈ Finset.Icc (-(r : ℤ)) r, ‖((j : ℤ) : ℂ)‖ ≤ r := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Complex.norm_intCast, abs_le]
      exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    set A : ℝ := β * Real.exp (Real.pi * (5 * r) ^ 2 * s / 2) with hA
    have w921373 : ∀ z ∈ Metric.sphere (0 : ℂ) (5 * r), ‖G z‖ ≤ A / (4 * r) ^ (2 * r + 1) := by
      intro z hzs
      rw [mem_sphere_zero_iff_norm] at hzs
      have hP : (4 * (r : ℝ)) ^ (2 * r + 1) ≤ ‖∏ j ∈ Finset.Icc (-(r : ℤ)) r, (z - j)‖ := by
        rw [norm_prod, ← hcard, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j hjm => ?_)
        have := norm_sub_norm_le z (j : ℂ)
        have := hj j hjm
        linarith
      have w164261 := hbound z
      rw [hzs] at w164261
      rw [le_div_iff₀ (by positivity)]
      calc ‖G z‖ * (4 * (r : ℝ)) ^ (2 * r + 1)
          ≤ ‖G z‖ * ‖∏ j ∈ Finset.Icc (-(r : ℤ)) r, (z - j)‖ :=
            mul_le_mul_of_nonneg_left hP (norm_nonneg _)
        _ = ‖F z‖ := by rw [hFG z, norm_mul, mul_comm]
        _ ≤ A := w164261
    have w112793 : ‖G t‖ ≤ A / (4 * r) ^ (2 * r + 1) := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hG.diffContOnCl
        (fun z hz => w921373 z (Metric.frontier_ball_subset_sphere hz)) (subset_closure ?_)
      rw [mem_ball_zero_iff]
      linarith
    have w462405 : ‖∏ j ∈ Finset.Icc (-(r : ℤ)) r, ((t : ℂ) - j)‖ ≤ (2 * (r : ℝ)) ^ (2 * r + 1) := by
      rw [norm_prod, ← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j hjm => ?_)
      have := norm_sub_le (t : ℂ) (j : ℂ)
      have := hj j hjm
      linarith
    have w261015 : ‖F t‖ ≤ A * (1 / 2) ^ (2 * r + 1) := by
      calc ‖F t‖ = ‖∏ j ∈ Finset.Icc (-(r : ℤ)) r, ((t : ℂ) - j)‖ * ‖G t‖ := by
            rw [hFG t, norm_mul]
        _ ≤ (2 * (r : ℝ)) ^ (2 * r + 1) * (A / (4 * r) ^ (2 * r + 1)) :=
            mul_le_mul w462405 w112793 (norm_nonneg _) (by positivity)
        _ = A * (1 / 2) ^ (2 * r + 1) := by
            have h4 : (4 * (r : ℝ)) ^ (2 * r + 1) = 2 ^ (2 * r + 1) * (2 * r) ^ (2 * r + 1) := by
              rw [← mul_pow]; ring
            rw [h4, one_div, inv_pow]
            field_simp
    have w036682 := w695032 r s hs hrs w581739
    calc ‖F t‖ ≤ A * (1 / 2) ^ (2 * r + 1) := w261015
      _ = β * (Real.exp (Real.pi * (5 * r) ^ 2 * s / 2) * (1 / 2) ^ (2 * r + 1)) := by rw [hA]; ring
      _ ≤ β * Real.exp (-1 / (90 * s)) := mul_le_mul_of_nonneg_left w036682 hβ
      _ ≤ 3 * β * Real.exp (-1 / (90 * s)) * Real.exp (Real.pi * t ^ 2 * s / 2) := by
        have h0 : 0 ≤ β * Real.exp (-1 / (90 * s)) := by positivity
        nlinarith

end w230523
