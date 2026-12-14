import P.M87253
import P.M31771

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : w209440 k d} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}

theorem w449565.w775634 (H : w449565 φ f b u x) {β : ℂ} {p p' : B →ₐ[ℂ] ℂ} (hp : p ∈ w715738 φ β) (hp' : p' ∈ w715738 φ β)
    (w713276 : p ≠ p') (h : Fin k → B) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w w' : B →ₐ[ℂ] ℂ, w' φ = w φ ∧
      (w φ, w f) ∈ u.w482450 (ball β r \ {β}) ∧ (w' φ, w' f) ∈ u.w482450 (ball β r \ {β}) ∧
      (w' φ, w' f) ∉ connectedComponentIn (u.w482450 (ball β r \ {β})) (w φ, w f) ∧
      ∀ a, ‖w (h a) - p (h a)‖ < ε ∧ ‖w' (h a) - p' (h a)‖ < ε := by
  obtain ⟨y, hy, hy'⟩ := w898936 ((H.finite β).subset (sdiff_subset (t := {p}))) (x := p) (by simp)
  have hδ : 0 < min ε (1 / 2) := lt_min hε one_half_pos
  have hlt : ∀ c : ℂ, ‖c - 1‖ < 1 / 2 → 1 / 2 < ‖c‖ := fun c hc => by
    have := norm_sub_norm_le (1 : ℂ) c
    rw [norm_one, norm_sub_rev] at this
    linarith
  let g : Option (Fin k) → B := fun o => o.elim y h
  obtain ⟨r₀, hr₀, hr⟩ := Metric.eventually_nhds_iff_ball.1
    ((H.basis.w732273 β (fun _ : Unit => y) one_half_pos).and
      ((H.basis.w835179 H.pos (H.finite β) hp g hδ).and
        (H.basis.w835179 H.pos (H.finite β) hp' g hδ)))
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨h₀, h₁⟩
  obtain ⟨T, hs, hT, hT'⟩ := ((H.cofinite.filter_mono (nhdsNE_le_cofinite β)).and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_mem_set.2 (ball_mem_nhds β h₀))).and
      eventually_mem_nhdsWithin)).exists
  obtain ⟨-, h₂, h₃⟩ := hr T (ball_subset_ball h₁.le hT)
  obtain ⟨w, rfl, hw⟩ := h₂ (H.w567692 hs)
  obtain ⟨w', e, hw'⟩ := h₃ (H.w567692 hs)
  have e : w' φ = w φ := e
  obtain ⟨hz, w337609⟩ := H.w497052 hs
  obtain ⟨hz', w206291⟩ := H.w497052 (w := w') (e ▸ hs)
  have hm : (w φ, w f) ∈ u.w482450 (ball β r \ {β}) := ⟨⟨hT, hT'⟩, hz.2⟩
  refine ⟨w, w', e, hm, ⟨e ▸ ⟨hT, hT'⟩, hz'.2⟩, fun hc => ?_,
    fun a => ⟨(hw (some a)).trans_le (min_le_left _ _), (hw' (some a)).trans_le (min_le_left _ _)⟩⟩
  have hsub : connectedComponentIn (u.w482450 (ball β r \ {β})) (w φ, w f) ⊆ u.w482450 univ := fun z hz =>
    ⟨mem_univ _, (connectedComponentIn_subset _ _ hz).2⟩
  have h₄ : ‖w y - p y‖ < 1 / 2 := (hw none).trans_le (min_le_right _ _)
  have h₅ : ‖w' y - p' y‖ < 1 / 2 := (hw' none).trans_le (min_le_right _ _)
  rw [hy] at h₄
  rw [hy' p' ⟨hp', w713276.symm⟩, sub_zero] at h₅
  obtain ⟨z, hz, w337609⟩ := isPreconnected_connectedComponentIn.intermediate_value hc (mem_connectedComponentIn hm)
    ((H.v166257 y).norm.mono hsub) (show (1 / 2 : ℝ) ∈ _ from ⟨by simpa only [w206291] using h₅.le,
      by simpa only [w337609] using (hlt _ h₄).le⟩)
  have w337609 : ‖x z y‖ = 1 / 2 := w337609
  obtain ⟨q, hq, hq'⟩ := (hr z.1 (ball_subset_ball h₁.le (connectedComponentIn_subset _ _ hz).1.1)).1 (x z)
    (H.point z (hsub hz)).1
  have h₆ := hq' ()
  rcases eq_or_ne q p with rfl | hqp
  · exact (hlt _ (hy ▸ h₆)).ne' w337609
  · rw [hy' q ⟨hq, hqp⟩, sub_zero] at h₆
    exact h₆.ne w337609

end w439130.w705092.w742786
