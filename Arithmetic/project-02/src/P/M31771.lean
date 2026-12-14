import P.M48703

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ : A} {b : Fin k → A}

private theorem v359387.v787995 (hb : v359387 φ b) {β : ℂ} (U : Ultrafilter (A →ₐ[ℂ] ℂ))
    (hU : Tendsto (fun w : A →ₐ[ℂ] ℂ => w φ) U (𝓝 β)) :
    ∃ x ∈ w715738 φ β, ∀ y, Tendsto (fun w : A →ₐ[ℂ] ℂ => w y) U (𝓝 (x y)) := by
  have hl : ∀ y, ∃ c, Tendsto (fun w : A →ₐ[ℂ] ℂ => w y) U (𝓝 c) := fun y => by
    obtain ⟨C, N, hC, h⟩ := hb.w127987 y
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) (C * (1 + (‖β‖ + 1) ^ 2) ^ N)).ultrafilter_le_nhds
      (U.map fun w => w y) (le_principal_iff.2 (mem_map.2 ((hU.norm.eventually
        (eventually_le_nhds (lt_add_one ‖β‖))).mono fun w hw => mem_closedBall_zero_iff.2 ((h w).trans (by gcongr)))))
    exact ⟨c, hc⟩
  choose x hx using hl
  have hc : ∀ c : ℂ, x (algebraMap ℂ A c) = c := fun c =>
    tendsto_nhds_unique (hx _) (tendsto_const_nhds.congr fun w => (w.commutes c).symm)
  refine ⟨⟨⟨⟨⟨x, by simpa only [map_one] using hc 1⟩, fun y z => ?_⟩, by simpa only [map_zero] using hc 0,
    fun y z => ?_⟩, hc⟩, tendsto_nhds_unique (hx φ) hU, hx⟩
  · exact tendsto_nhds_unique (hx _) (by simpa only [map_mul] using (hx y).mul (hx z))
  · exact tendsto_nhds_unique (hx _) (by simpa only [map_add] using (hx y).add (hx z))

private theorem v359387.w777856 (hb : v359387 φ b) (y : A) : ∃ N : ℂ[X],
    (∀ x : A →ₐ[ℂ] ℂ, x y = 0 → N.eval (x φ) = 0) ∧ ∀ (T : ℂ) (w : Fin k → A →ₐ[ℂ] ℂ), Function.Injective w →
      (∀ i, w i ∈ w715738 φ T) → N.eval T = ∏ i, w i y := by
  obtain ⟨M, hM⟩ := hb.w227578 fun a => y * b a
  refine ⟨M.det, fun x h₀ => ?_, fun T w hw hT => mul_right_cancel₀ (hb.v121621 hw hT) ?_⟩
  · have hx : x ∈ w715738 φ (x φ) := rfl
    rw [← coe_evalRingHom, RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun a => x (b a), fun h₁ => ?_, funext fun a => ?_⟩
    · obtain ⟨q, hq, -⟩ := hb 1
      have h₂ := congrArg x hq
      rw [w851885 hx, map_one, Finset.sum_eq_zero fun a _ => by rw [show x (b a) = 0 from congrFun h₁ a, mul_zero]]
        at h₂
      exact one_ne_zero h₂
    · have h₂ := congrArg x (hM a)
      rw [w851885 hx, map_mul, h₀, zero_mul] at h₂
      exact h₂.symm
  · rw [← v937275 hT hM, ← Matrix.det_mul_column]
    simp only [map_mul, Matrix.of_apply]

theorem v359387.w732273 (hb : v359387 φ b) (β : ℂ) {ι : Type} [Finite ι] (h : ι → A) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ T in 𝓝 β, ∀ w ∈ w715738 φ T, ∃ x ∈ w715738 φ β, ∀ a, ‖w (h a) - x (h a)‖ < ε := by
  refine eventually_comap.1 (mem_iff_ultrafilter.2 fun U hU => ?_)
  obtain ⟨x, hx, hl⟩ := hb.v787995 U (tendsto_iff_comap.2 hU)
  exact (eventually_all.2 fun a => (hl (h a)).eventually (ball_mem_nhds _ hε)).mono fun w hw =>
    ⟨x, hx, fun a => mem_ball_iff_norm.1 (hw a)⟩

theorem v359387.w835179 (hb : v359387 φ b) (hk : 0 < k) {β : ℂ} (hβ : (w715738 φ β).Finite)
    {x : A →ₐ[ℂ] ℂ} (hx : x ∈ w715738 φ β) {ι : Type} [Finite ι] (h : ι → A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in 𝓝 β, (w715738 φ T).ncard = k → ∃ w ∈ w715738 φ T, ∀ a, ‖w (h a) - x (h a)‖ < ε := by
  obtain ⟨y, hy, hy'⟩ := w898936 (hβ.subset (sdiff_subset (t := {x}))) (x := x) (by simp)
  obtain ⟨N, hN, hN'⟩ := hb.w777856 (1 - y)
  have h₀ : N.eval β = 0 := (show x φ = β from hx) ▸ hN x (by rw [map_sub, map_one, hy, sub_self])
  have h₁ : ∀ᶠ T in 𝓝 β, ‖N.eval T‖ < (1 / 2) ^ k :=
    N.continuous.norm.continuousAt.eventually_lt continuousAt_const (by rw [h₀, norm_zero]; positivity)
  filter_upwards [h₁, hb.w732273 β (fun o : Option ι => o.elim y h) (lt_min hε one_half_pos)]
    with T h₁ h₂ hT
  by_contra hn
  obtain ⟨w, hw, hr⟩ := w311384 hk hT
  have hm : ∀ i, w i ∈ w715738 φ T := fun i => hr ▸ mem_range_self i
  refine h₁.not_ge ?_
  rw [hN' T w hw hm, norm_prod, ← Fin.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => one_half_pos.le) fun i _ => ?_
  obtain ⟨q, hq, hq'⟩ := h₂ _ (hm i)
  have w255491 : q ≠ x := fun e => hn ⟨w i, hm i, fun a => e ▸ (hq' (some a)).trans_le (min_le_left _ _)⟩
  have h₃ : ‖w i y - q y‖ < 1 / 2 := (hq' none).trans_le (min_le_right _ _)
  have h₄ := norm_sub_norm_le (1 : ℂ) (w i y)
  rw [hy' q ⟨hq, w255491⟩, sub_zero] at h₃
  rw [map_sub, map_one]
  rw [norm_one] at h₄
  linarith

end w439130.w705092.w742786
