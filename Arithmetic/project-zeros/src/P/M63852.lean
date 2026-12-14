module

public import P.M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w413812

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}

theorem w240561 (hx : 1 ≤ w231743.x) (ν : Fin w231743.N) (τ : L ≃ₐ[ℚ] L) :
    ∫ u in (0 : ℝ)..Real.log w231743.x,
        w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u ^ 2 * Real.exp (-u) ≤
      (w231743.num ν : ℝ) ^ 2 * Real.exp (-((w231743.start ν : ℝ) * w231743.η)) := by
  have hx0 : 0 < w231743.x := by linarith
  have hη : 0 < w231743.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w231743.w835297
  have w463900 : 0 ≤ Real.log w231743.x := Real.log_nonneg hx
  have w428549 : 0 ≤ (w231743.start ν : ℝ) * w231743.η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have w009632 : ∀ u, u < (w231743.start ν : ℝ) * w231743.η →
      w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u = 0 := by
    intro u hu
    simp [w697876, not_le.mpr hu]
  have w641884 : ∀ u, w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u ^ 2 ≤ (w231743.num ν : ℝ) ^ 2 := by
    intro u
    simp only [w697876]
    split_ifs
    · exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast w231743.w267505 ν τ _) 2
    · rw [zero_pow two_ne_zero]
      positivity
  have hE : ∀ p q : ℝ, ∫ u in p..q, Real.exp (-u) = Real.exp (-p) - Real.exp (-q) := by
    intro p q
    rw [intervalIntegral.integral_comp_neg (fun u => Real.exp u), integral_exp]
  have hR : 0 ≤ (w231743.num ν : ℝ) ^ 2 * Real.exp (-((w231743.start ν : ℝ) * w231743.η)) := by positivity
  suffices H : ∀ f : ℝ → ℝ,
      (∀ u, f u = w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u ^ 2 * Real.exp (-u)) →
      ∫ u in (0 : ℝ)..Real.log w231743.x, f u ≤ (w231743.num ν : ℝ) ^ 2 * Real.exp (-((w231743.start ν : ℝ) * w231743.η)) from
    H (fun u => w697876 w231743.η (fun j => (w231743.ψ ν τ j : ℝ)) (w231743.start ν) u ^ 2 * Real.exp (-u)) (fun _ => rfl)
  intro f hfe
  have w029106 : ∀ u, u < (w231743.start ν : ℝ) * w231743.η → f u = 0 := by
    intro u hu
    rw [hfe, w009632 u hu]
    ring
  have hfb : ∀ u, f u ≤ (w231743.num ν : ℝ) ^ 2 * Real.exp (-u) := by
    intro u
    rw [hfe]
    exact mul_le_mul_of_nonneg_right (w641884 u) (Real.exp_pos _).le
  by_cases hf : IntervalIntegrable f MeasureTheory.volume 0 (Real.log w231743.x)
  swap
  · rw [intervalIntegral.integral_undef hf]
    exact hR
  rcases le_or_gt ((w231743.start ν : ℝ) * w231743.η) (Real.log w231743.x) with hle | hlt
  · have h1 : IntervalIntegrable f MeasureTheory.volume 0 ((w231743.start ν : ℝ) * w231743.η) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le w428549, Set.uIcc_of_le w463900]
        exact Set.Icc_subset_Icc le_rfl hle)
    have h2 : IntervalIntegrable f MeasureTheory.volume ((w231743.start ν : ℝ) * w231743.η) (Real.log w231743.x) :=
      hf.mono_set (by
        rw [Set.uIcc_of_le hle, Set.uIcc_of_le w463900]
        exact Set.Icc_subset_Icc w428549 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have A : ∫ u in (0 : ℝ)..((w231743.start ν : ℝ) * w231743.η), f u ≤
        ∫ u in (0 : ℝ)..((w231743.start ν : ℝ) * w231743.η), (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo w428549 h1 intervalIntegrable_const
        (fun u hu => (w029106 u hu.2).le)
    have B : ∫ u in ((w231743.start ν : ℝ) * w231743.η)..Real.log w231743.x, f u ≤
        ∫ u in ((w231743.start ν : ℝ) * w231743.η)..Real.log w231743.x, (w231743.num ν : ℝ) ^ 2 * Real.exp (-u) :=
      intervalIntegral.integral_mono_on hle h2
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun u _ => hfb u)
    rw [intervalIntegral.integral_zero] at A
    rw [intervalIntegral.integral_const_mul, hE] at B
    have hpos : 0 ≤ (w231743.num ν : ℝ) ^ 2 * Real.exp (-Real.log w231743.x) := by positivity
    nlinarith
  · have A : ∫ u in (0 : ℝ)..Real.log w231743.x, f u ≤ ∫ u in (0 : ℝ)..Real.log w231743.x, (0 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo w463900 hf intervalIntegrable_const
        (fun u hu => (w029106 u (hu.2.trans hlt)).le)
    rw [intervalIntegral.integral_zero] at A
    linarith

end w920300.w413812
