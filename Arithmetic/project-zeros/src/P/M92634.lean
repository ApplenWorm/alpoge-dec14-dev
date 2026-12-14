module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.DiscreteSubset

@[expose] public section

namespace w920300.w166495

open Filter Topology

namespace w503185

def w195482 (c : ℂ) (h : ℂ → ℂ) : Set ℂ := {z | ‖z - c‖ ≤ 7 / 4 ∧ h z = 0}

theorem w708777 {h : ℂ → ℂ} {c : ℂ} (hh : Differentiable ℂ h) (hc : h c ≠ 0) :
    (w195482 c h).Finite := by
  have hK : IsCompact (Metric.closedBall c (7 / 4)) := isCompact_closedBall c _
  have hU : AnalyticOnNhd ℂ h (Metric.closedBall c (7 / 4)) := fun z _ => hh.analyticAt z
  have hconn : IsConnected (Metric.closedBall c (7 / 4 : ℝ)) :=
    (convex_closedBall c _).isConnected (Metric.nonempty_closedBall.mpr (by norm_num))
  have hs := hU.preimage_zero_mem_codiscreteWithin hc
    (Metric.mem_closedBall_self (by norm_num)) hconn
  refine (hK.finite_sdiff_of_mem_codiscreteWithin hs).subset ?_
  rintro z ⟨hz, w333658⟩
  refine ⟨?_, by simp [w333658]⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hz

theorem v796581 {h : ℂ → ℂ} (hh : Differentiable ℂ h) (w : ℂ) (hw : h w ≠ 0)
    (z : ℂ) : analyticOrderAt h z ≠ ⊤ := by
  intro htop
  have h0 : h =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have hU : AnalyticOnNhd ℂ h Set.univ := fun x _ => hh.analyticAt x
  exact hw (hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) h0 (Set.mem_univ w))

theorem w070156 {h : ℂ → ℂ} {c ρ : ℂ} (hh : Differentiable ℂ h) (hc : h c ≠ 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g ρ ≠ 0 ∧
      (∀ z, z ≠ ρ → (g z = 0 ↔ h z = 0)) ∧ ∀ z, h z = (z - ρ) ^ m * g z := by
  set m := analyticOrderNatAt h ρ
  obtain ⟨g₀, hg₀, w834240, hfg⟩ :=
    (hh.analyticAt ρ).analyticOrderAt_ne_top.mp (v796581 hh c hc ρ)
  classical
  let g : ℂ → ℂ := fun z => if z = ρ then g₀ ρ else h z / (z - ρ) ^ m
  have w063454 : ∀ z, z ≠ ρ → g z = h z / (z - ρ) ^ m := fun z hz => by simp [g, hz]
  have w462571 : ∀ z, z ≠ ρ → (z - ρ) ^ m ≠ 0 := fun z hz => pow_ne_zero _ (sub_ne_zero.mpr hz)
  refine ⟨m, g, fun z => ?_, by simp [g, w834240], fun z hz => ?_, fun z => ?_⟩
  · by_cases hz : z = ρ
    · subst hz
      have heq : g =ᶠ[𝓝 z] g₀ := by
        filter_upwards [hfg] with w hw
        by_cases hwz : w = z
        · subst hwz
          simp [g]
        · rw [w063454 w hwz, hw, smul_eq_mul, mul_div_cancel_left₀ _ (w462571 w hwz)]
      exact hg₀.differentiableAt.congr_of_eventuallyEq heq
    · have heq : g =ᶠ[𝓝 z] fun w => h w / (w - ρ) ^ m := by
        filter_upwards [eventually_ne_nhds hz] with w hw
        exact w063454 w hw
      exact ((hh z).div ((differentiableAt_id.sub_const ρ).pow m)
        (w462571 z hz)).congr_of_eventuallyEq heq
  · rw [w063454 z hz, div_eq_zero_iff]
    exact ⟨fun h' => h'.resolve_right (w462571 z hz), Or.inl⟩
  · by_cases hz : z = ρ
    · subst hz
      have h0 := hfg.self_of_nhds
      simp only [smul_eq_mul] at h0
      rw [h0, show g z = g₀ z by simp [g]]
    · rw [w063454 z hz, mul_div_cancel₀ _ (w462571 z hz)]

theorem w823081 (k : ℕ) : ∀ (h : ℂ → ℂ) (c : ℂ), Differentiable ℂ h → h c ≠ 0 →
    (w195482 c h).ncard = k →
    ∃ (n : ℕ) (ρ : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, ‖ρ i - c‖ ≤ 7 / 4) ∧ Differentiable ℂ g ∧
      (∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) ∧ ∀ z, h z = (∏ i, (z - ρ i)) * g z := by
  induction k with
  | zero =>
    intro h c hh hc hk
    have hempty : w195482 c h = ∅ :=
      (Set.ncard_eq_zero (w708777 hh hc)).mp hk
    refine ⟨0, Fin.elim0, h, fun i => i.elim0, hh, fun z hz h0 => ?_, fun z => by simp⟩
    have hmem : z ∈ w195482 c h := ⟨hz, h0⟩
    rw [hempty] at hmem
    exact hmem
  | succ k ih =>
    intro h c hh hc hk
    have hfin := w708777 hh hc
    obtain ⟨ρ, hρ⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hk]; exact Nat.succ_ne_zero k)
    have w770969 : ρ ≠ c := fun w770969 => hc (w770969 ▸ hρ.2)
    obtain ⟨m, g, hg, w206356, w101753, w922449⟩ := w070156 (ρ := ρ) hh hc
    have w783857 : g c ≠ 0 := fun h0 => hc ((w101753 c w770969.symm).mp h0)
    have w181343 : w195482 c g = w195482 c h \ {ρ} := by
      ext z
      by_cases hz : z = ρ
      · subst hz
        simp [w195482, w206356]
      · simp [w195482, hz, w101753 z hz]
    have w105152 : (w195482 c g).ncard = k := by
      have := hfin.to_subtype
      rw [w181343, Set.ncard_diff_singleton_of_mem hρ, hk]
      rfl
    obtain ⟨n, w528699, g', w691115, hg', w929918, hgg'⟩ := ih g c hg w783857 w105152
    refine ⟨m + n, Fin.append (fun _ : Fin m => ρ) w528699, g', ?_, hg', w929918, fun z => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · simpa [Fin.append_left] using hρ.1
      · simpa [Fin.append_right] using w691115 i
    · rw [w922449 z, hgg' z, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      ring

end w503185

theorem w188078 (f : ℂ → ℂ) (c : ℂ) (hf : Differentiable ℂ f) (hc : f c ≠ 0) :
    ∃ (n : ℕ) (ρ : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, ‖ρ i - c‖ ≤ 7 / 4) ∧ Differentiable ℂ g ∧
      (∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) ∧ ∀ z, f z = (∏ i, (z - ρ i)) * g z :=
  w503185.w823081 _ f c hf hc rfl

end w920300.w166495
