import P.M02967
import P.M87253

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : w209440 k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}
  {β : ℂ} {ι : Type} [Fintype ι] {e : ι → ℕ} {σ : ι → ℂ → ℂ × ℂ} {r : ℝ}

private theorem w033671 {n : ℕ} (hn : 0 < n) (hr : 0 < r) : {s : ℂ | ‖s‖ ^ n < r} ∈ 𝓝 (0 : ℂ) :=
  (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa [hn.ne'] using hr)

theorem w267399.v475013 (hE : w267399 u Δ β e σ r) (H : w147075 φ f b u Δ x) (i : ι) (y : B) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G =ᶠ[𝓝[≠] 0] fun s => x (σ i s) y := by
  obtain ⟨⟨w499379, -⟩, w700477⟩ := (H.regular fun z => x z y).1 ⟨y, fun _ _ => rfl⟩
  obtain ⟨ρ, hρ, M, hM⟩ := w700477 β
  have hs := w033671 (hE.index_pos i) (lt_min hE.pos hρ)
  have hsub : {s : ℂ | ‖s‖ ^ e i < min r ρ} \ {0} ⊆ w940834 (e i) r := fun s h => ⟨h.2, (lt_min_iff.1 h.1).1⟩
  refine ⟨_, (Complex.differentiableOn_update_limUnder_of_bddAbove hs ((hE.w499379 _ w499379 i).mono hsub)
    ⟨M, ?_⟩).analyticAt hs, ?_⟩
  · rintro _ ⟨s, h, rfl⟩
    obtain ⟨h₁, h₂⟩ := hE.mem i s (hsub h)
    refine hM _ ⟨?_, h₁.2⟩
    rw [h₂, mem_ball_iff_norm, add_sub_cancel_left, norm_pow]
    exact (lt_min_iff.1 h.1).2
  · filter_upwards [self_mem_nhdsWithin] with s h
    exact Function.update_of_ne h _ _

theorem w267399.v607141 (hE : w267399 u Δ β e σ r) (H : w147075 φ f b u Δ x) (i : ι) :
    ∃ p ∈ w715738 φ β, ∀ y, Tendsto (fun s => x (σ i s) y) (𝓝[≠] 0) (𝓝 (p y)) := by
  have h : ∀ y, ∃ c, Tendsto (fun s => x (σ i s) y) (𝓝[≠] 0) (𝓝 c) := fun y =>
    let ⟨G, hG, hG'⟩ := hE.v475013 H i y
    ⟨G 0, hG.continuousAt.continuousWithinAt.tendsto.congr' hG'⟩
  choose p hp using h
  have hc : ∀ c, p (algebraMap ℂ B c) = algebraMap ℂ ℂ c := fun c =>
    tendsto_nhds_unique (hp _) (by simpa only [AlgHom.commutes] using tendsto_const_nhds)
  refine ⟨{ toFun := p
            map_one' := by simpa only [map_one] using hc 1
            map_mul' := fun y z => tendsto_nhds_unique (hp _) (by simpa only [map_mul] using (hp y).mul (hp z))
            map_zero' := by simpa only [map_zero] using hc 0
            map_add' := fun y z => tendsto_nhds_unique (hp _) (by simpa only [map_add] using (hp y).add (hp z))
            commutes' := hc }, tendsto_nhds_unique (hp φ) ?_, hp⟩
  have h₀ : Tendsto (fun s : ℂ => β + s ^ e i) (𝓝[≠] 0) (𝓝 β) := tendsto_nhdsWithin_of_tendsto_nhds
    (Continuous.tendsto' (by fun_prop) _ _ (by simp [(hE.index_pos i).ne']))
  refine h₀.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (w033671 (hE.index_pos i) hE.pos)]
    with s h₁ h₂
  obtain ⟨h₃, h₄⟩ := hE.mem i s ⟨h₁, h₂⟩
  rw [(H.point _ h₃).1, h₄]

theorem w416717 {F G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (hF : G =ᶠ[𝓝[≠] 0] F) {n : ℕ}
    (h : ∀ m < n, iteratedDeriv m G 0 = 0) : v028199.w038964 F n := by
  obtain ⟨g, hg, w839725⟩ := (natCast_le_analyticOrderAt hG).1
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hG).2 h)
  refine ⟨‖g 0‖ + 1, ?_⟩
  filter_upwards [hF, nhdsWithin_le_nhds w839725,
    nhdsWithin_le_nhds (hg.continuousAt.norm.eventually_lt_const (lt_add_one ‖g 0‖))] with s h₁ h₂ h₃
  rw [← h₁, h₂, sub_zero, norm_smul, norm_pow, zpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right h₃.le (by positivity)

end w439130.w705092.w742786
