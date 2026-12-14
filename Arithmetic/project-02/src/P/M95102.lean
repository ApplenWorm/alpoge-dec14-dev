import P.M47489
import P.M86612
import P.M99649

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace w439130.w705092.w738162.w438592.w225677.w654023

open w439130.w705092.w151119.w438592.w643926 w092378

theorem w551381 {y : ℂ⸨X⸩} (hy : y ∈ v758082) (hy0 : y ≠ 0) :
    ∃ ε > 0, ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → w021680 y s ≠ 0 := by
  have hk : ∀ n < y.order, y.coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have hT := w263397.w591979 hy y.order hk
  have w000881 := hT.eventually_ne
    (HahnSeries.coeff_orderTop_ne (HahnSeries.order_eq_orderTop_of_ne_zero hy0).symm)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at w000881
  obtain ⟨ε, hε, w713276⟩ := w000881
  refine ⟨ε, hε, fun s hs w211589 h => ?_⟩
  have := w713276 (by rwa [dist_zero_right]) hs
  exact this (by rw [show (∑' n : ℤ, y.coeff n * s ^ n) = w021680 y s from rfl, h, zero_mul])

theorem w878749 {y : ℂ⸨X⸩} (hy : y ∈ v758082) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → w021680 y s = 0) : y = 0 := by
  by_contra hy0
  obtain ⟨δ, hδ, w713276⟩ := w551381 hy hy0
  set t : ℝ := min ε δ / 2 with ht
  have w846707 : 0 < t := by positivity
  have w276637 : t < ε := by have := min_le_left ε δ; linarith
  have w974696 : t < δ := by have := min_le_right ε δ; linarith
  have w082701 : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg w846707.le]
  have hs0 : (t : ℂ) ≠ 0 := by exact_mod_cast w846707.ne'
  exact w713276 t hs0 (by rw [w082701]; exact w974696) (h t hs0 (by rw [w082701]; exact w276637))

theorem w032552 {y : ℂ⸨X⸩} (hy : y ∈ v758082) :
    DifferentiableOn ℂ (w021680 y) (ball 0 1 \ {0}) := fun _ hs =>
  (w263397.v691828 hy hs.2
    (mem_ball_zero_iff.mp hs.1)).differentiableAt.differentiableWithinAt

theorem w414623 {y : ℂ⸨X⸩} (hy : y ∈ v758082) (hy0 : y ≠ 0) :
    {s ∈ ball (0 : ℂ) 1 \ {0} | w021680 y s = 0}.Countable := by
  have hiso := w539620.w248564 one_pos (w032552 hy)
    (w551381 hy hy0)
  have hc := w539620.w556710 (r := 1) (S := {t | w021680 y t = 0})
    fun s hs => hiso s hs
  refine hc.mono ?_
  intro s hs
  exact ⟨hs.1.1, hs.2⟩

theorem w743436 {y : ℂ⸨X⸩} (hy : y ∈ v758082)
    (h0 : ∀ n < 0, y.coeff n = 0) :
    DifferentiableOn ℂ (Function.update (w021680 y) 0 (y.coeff 0)) (ball 0 1) := by
  have hT : Tendsto (w021680 y) (𝓝[≠] 0) (𝓝 (y.coeff 0)) := by
    have := w263397.w591979 hy 0 h0
    simp only [neg_zero, zpow_zero, mul_one] at this
    exact this
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ ({0} : Set ℂ) := by
    intro s _
    by_cases hs : s = 0
    · exact ⟨1, one_pos, fun t _ w082701 => by rw [hs] at w082701; exact w082701⟩
    · refine ⟨‖s‖, norm_pos_iff.mpr hs, fun t ht _ w285409 => ?_⟩
      rw [Set.mem_singleton_iff] at w285409
      rw [w285409, mem_ball, dist_zero_left] at ht
      exact lt_irrefl _ ht
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ {0}, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s → ‖w021680 y t‖ ≤ C := by
    rintro s ⟨-, hs⟩
    rw [Set.mem_singleton_iff] at hs
    subst hs
    have w000881 := hT.norm.eventually (gt_mem_nhds (lt_add_one ‖y.coeff 0‖))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at w000881
    obtain ⟨ε, hε, hle⟩ := w000881
    exact ⟨ε, hε, ‖y.coeff 0‖ + 1, fun t ht w082701 => (hle ht w082701).le⟩
  obtain ⟨g, hg, hgf⟩ := w539620.w437619 hS
    (w032552 hy) hb
  have hg0 : g 0 = y.coeff 0 := by
    have hc : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
      ((hg 0 (mem_ball_self one_pos)).continuousWithinAt.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).tendsto.mono_left nhdsWithin_le_nhds
    have heq : w021680 y =ᶠ[𝓝[≠] 0] g := by
      filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
        with t ht w285409
      exact (hgf t ⟨ht.2, w285409⟩).symm
    exact tendsto_nhds_unique hc (hT.congr' heq)
  refine hg.congr fun s hs => ?_
  by_cases hs0 : s = 0
  · subst hs0
    rw [Function.update_self, hg0]
  · rw [Function.update_of_ne hs0]
    exact (hgf s ⟨hs, hs0⟩).symm

end w439130.w705092.w738162.w438592.w225677.w654023
