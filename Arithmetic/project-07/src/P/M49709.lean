module
public import P.M82230
public import P.M96587

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem w632883 {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂)
    (h₃ : L.g₃ = L'.g₃) : L.weierstrassP =ᶠ[𝓝[≠] 0] L'.weierstrassP := by
  have w394784 : L.G 4 = L'.G 4 := by
    simp only [PeriodPair.g₂] at h₂
    linear_combination h₂ / 60
  have w816346 : L.G 6 = L'.G 6 := by
    simp only [PeriodPair.g₃] at h₃
    linear_combination h₃ / 140
  have hsplit : ∀ (M : PeriodPair) (z : ℂ),
      M.weierstrassPExcept 0 z = M.weierstrassP z - 1 / z ^ 2 := by
    intro M z
    have := M.weierstrassPExcept_def 0 z
    simp only [ZeroMemClass.coe_zero, sub_zero] at this
    rw [this]
    simp
    ring
  have hP : ∀ (M : PeriodPair) {y : ℂ}, y ∉ M.lattice →
      HasDerivAt M.weierstrassP (M.derivWeierstrassP y) y := by
    intro M y hy
    have := (M.analyticOnNhd_weierstrassP y hy).differentiableAt.hasDerivAt
    rwa [PeriodPair.deriv_weierstrassP] at this
  set D : ℂ → ℂ := fun z ↦ L.weierstrassPExcept 0 z - L'.weierstrassPExcept 0 z with hD
  set w : ℂ → ℂ := fun z ↦ 6 * (L.weierstrassPExcept 0 z + L'.weierstrassPExcept 0 z) with hw
  have hua : AnalyticAt ℂ (L.weierstrassPExcept 0) 0 := L.analyticAt_weierstrassPExcept 0
  have w110145 : AnalyticAt ℂ (L'.weierstrassPExcept 0) 0 := L'.analyticAt_weierstrassPExcept 0
  have w838079 : AnalyticAt ℂ D 0 := hua.sub w110145
  have hwa : AnalyticAt ℂ w 0 := by fun_prop
  have h0 : ∀ k ≤ 4, iteratedDeriv k D 0 = 0 := by
    intro k hk
    rw [hD, iteratedDeriv_fun_sub hua.contDiffAt w110145.contDiffAt,
      L.iteratedDeriv_weierstrassPExcept_self, L'.iteratedDeriv_weierstrassPExcept_self]
    interval_cases k
    · simp
    · simp [L.G_eq_zero_of_odd 3 (by decide), L'.G_eq_zero_of_odd 3 (by decide)]
    · simp [w394784]
    · simp [L.G_eq_zero_of_odd 5 (by decide), L'.G_eq_zero_of_odd 5 (by decide)]
    · simp [w816346]
  have hN : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → z ∉ L.lattice ∧ z ∉ L'.lattice := by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0,
      L'.compl_lattice_sdiff_singleton_mem_nhds 0] with z h h' hz
    simp_all
  have hderiv : ∀ y : ℂ, (∀ᶠ x in 𝓝 y, x ∉ L.lattice ∧ x ∉ L'.lattice) →
      HasDerivAt D (L.derivWeierstrassP y - L'.derivWeierstrassP y) y := by
    intro y hy
    refine ((hP L hy.self_of_nhds.1).sub (hP L' hy.self_of_nhds.2)).congr_of_eventuallyEq ?_
    filter_upwards [hy] with x _
    simp only [hD, hsplit, Pi.sub_apply]
    ring
  have hE : ∀ᶠ z in 𝓝 (0 : ℂ), z ^ 2 * iteratedDeriv 2 D z - 12 * D z = z ^ 2 * w z * D z := by
    filter_upwards [hN.eventually_nhds] with z hz
    by_cases w333658 : z = 0
    · subst w333658
      simp [hD]
    have w926297 : ∀ᶠ y in 𝓝 z, y ∉ L.lattice ∧ y ∉ L'.lattice := by
      filter_upwards [hz, isOpen_ne.mem_nhds w333658] with y hy hy0 using hy hy0
    have hD1 : deriv D =ᶠ[𝓝 z] fun y ↦ L.derivWeierstrassP y - L'.derivWeierstrassP y := by
      filter_upwards [w926297.eventually_nhds] with y hy
      exact (hderiv y hy).deriv
    have w750152 : HasDerivAt (deriv D)
        ((6 * L.weierstrassP z ^ 2 - L.g₂ / 2) - (6 * L'.weierstrassP z ^ 2 - L'.g₂ / 2)) z :=
      ((w130844 L w926297.self_of_nhds.1).sub
        (w130844 L' w926297.self_of_nhds.2)).congr_of_eventuallyEq hD1
    rw [iteratedDeriv_succ, iteratedDeriv_one, w750152.deriv]
    simp only [hD, hw, hsplit, h₂]
    field_simp
    ring
  have hD0 := w185846 w838079 hwa h0 hE
  filter_upwards [nhdsWithin_le_nhds hD0] with z hz
  simp only [hD, Pi.zero_apply, hsplit] at hz
  linear_combination hz

end w387988
