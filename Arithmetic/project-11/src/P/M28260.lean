import P.M68960
import P.M64882
import P.M82500
import P.M95527

section

noncomputable section

namespace w403962.w525494

open _root_.NumberField Module

private theorem w316282 (F : Type) [Field F] [NumberField F] : 0 ≤ w439130.v896959.w627752 F :=
  add_nonneg zero_le_one <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem w167599 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 1 ≤ r) (y : 𝓞 F)
    (hy : y ≠ 0) :
    ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * w439130.v896959.w627752
        F ∧
      w439130.v896959.w168457 (y * ζ ^ r) ≤ w370835 y / finrank ℚ F + r * w439130.v896959.w627752 F ∧
      w439130.v896959.w168457 α ≤ w439130.v896959.w168457 y / r + finrank ℚ F * w439130.v896959.w627752 F := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have w970660 := w316282 F
  have hN := (w408138 y hy).1
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨g, hg⟩ : ∃ g : InfinitePlace F → ℝ,
      ∀ w, g w = (w370835 y / finrank ℚ F - Real.log (w (y : F))) / r := ⟨_, fun _ ↦ rfl⟩
  have w840286 : ∀ w, (r : ℝ) * g w = w370835 y / finrank ℚ F - Real.log (w (y : F)) := fun w ↦ by
    rw [hg, mul_div_assoc', mul_div_cancel_left₀ _ hr'.ne']
  have w100210 : ∑ w, (w.mult : ℝ) * g w = 0 := by
    have : ∑ w, (w.mult : ℝ) * g w = ((∑ w : InfinitePlace F, (w.mult : ℝ)) *
        (w370835 y / finrank ℚ F) -
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hg]; ring
    rw [this, hm, w742402 y hy, mul_div_cancel₀ _ hd.ne', sub_self, zero_div]
  obtain ⟨ζ, -, w396909, hζ⟩ := w371637 (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun w ↦ Real.exp (g w)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Ideal.absNorm_top, Nat.cast_one]
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum, w100210, Real.exp_zero]
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast w396909
  have w232765 : ∀ w : InfinitePlace F, 0 < w (ζ : F) := fun w ↦ InfinitePlace.pos_iff.2 hζ'
  have w744207 : ∀ w, Real.log (w (ζ : F)) ≤ w439130.v896959.w627752 F + g w := fun w ↦ by
    rw [Real.log_le_iff_le_exp (w232765 w), Real.exp_add]
    exact hζ w
  obtain ⟨ρ, w013895⟩ : ∃ ρ : InfinitePlace F → ℝ,
      ∀ w, ρ w = Real.log (w (ζ : F)) - (w439130.v896959.w627752 F + g w) := ⟨_, fun _ ↦ rfl⟩
  have w401770 : ∀ w, ρ w ≤ 0 := fun w ↦ by
    rw [w013895]
    exact sub_nonpos.2 (w744207 w)
  have w786804 : ∀ w, (w.mult : ℝ) * ρ w ≤ 0 := fun w ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (w401770 w)
  have w364670 : w370835 ζ = finrank ℚ F * w439130.v896959.w627752 F + ∑ w, (w.mult : ℝ) * ρ w := by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (ζ : F)) =
        w.mult * w439130.v896959.w627752 F + w.mult * g w + w.mult * ρ w := fun w ↦ by rw [w013895]; ring
    rw [← w742402 ζ w396909, Finset.sum_congr rfl fun w _ ↦ e w,
      Finset.sum_add_distrib, Finset.sum_add_distrib, w100210, ← Finset.sum_mul, hm, add_zero]
  have w988215 : ∀ w, ∑ w', (w'.mult : ℝ) * ρ w' ≤ ρ w := fun w ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    refine add_le_of_le_of_nonpos ?_ (Finset.sum_nonpos fun w' _ ↦ w786804 w')
    exact (mul_le_mul_of_nonpos_right InfinitePlace.one_le_mult (w401770 w)).trans_eq (one_mul _)
  have w931515 : w370835 ζ ≤ finrank ℚ F * w439130.v896959.w627752 F := by
    rw [w364670]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun w _ ↦ w786804 w)
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = |Algebra.norm ℤ ζ| := ⟨_, rfl⟩
  have w531079 : ζ * α = s := by rw [mul_comm, hα, hs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hs0 : s ≠ 0 := hs ▸ abs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 w396909)
  have w416842 : Real.log |(s : ℝ)| = w370835 ζ := by
    rw [hs, Int.cast_abs, abs_abs]
    rfl
  refine ⟨ζ, α, s, hs0, w531079, w416842 ▸ w931515, ?_, ?_⟩
  · refine w130867 _ (add_nonneg (div_nonneg hN hd.le)
      (mul_nonneg hr'.le w970660)) fun w ↦ ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    change w ((y : F) * (ζ : F) ^ r) ≤ _
    rw [map_mul, map_pow, ← Real.log_le_iff_le_exp (mul_pos hwy (pow_pos (w232765 w) r)),
      Real.log_mul hwy.ne' (pow_pos (w232765 w) r).ne', Real.log_pow]
    have h := mul_le_mul_of_nonneg_left (w744207 w) hr'.le
    rw [mul_add, w840286] at h
    linear_combination h
  · refine w130867 _ (add_nonneg
      (div_nonneg (Real.log_nonneg (le_max_left _ _)) hr'.le) (mul_nonneg hd.le w970660)) fun w ↦ ?_
    have hF : (ζ : F) * α = s := by
      rw [← map_intCast (algebraMap (𝓞 F) F), ← w531079, map_mul]
    have hα' : (α : F) ≠ 0 := right_ne_zero_of_mul (hF ▸ Int.cast_ne_zero.2 hs0)
    have w007650 : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have hw : w (ζ : F) * w (α : F) = |(s : ℝ)| := by
      rw [← map_mul, hF, InfinitePlace.map_intCast, Int.norm_eq_abs]
    have w609077 : Real.log (w (α : F)) = w370835 ζ - Real.log (w (ζ : F)) := by
      rw [← w416842, ← hw, Real.log_mul (w232765 w).ne' w007650.ne']
      ring
    have w731111 : -g w ≤ w439130.v896959.w168457 y / r := by
      have h3 : -g w = (Real.log (w (y : F)) - w370835 y / finrank ℚ F) / r := by
        rw [hg]
        ring
      rw [h3, div_le_div_iff_of_pos_right hr']
      linear_combination w685636 y hy w + div_nonneg hN hd.le
    rw [← Real.log_le_iff_le_exp w007650, w609077, w364670]
    linear_combination w988215 w + w731111 + w970660 + w013895 w

end w403962.w525494
