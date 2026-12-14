module

public import P.M82523
import P.M81303

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

private theorem w784594 (ξ η : w628217 Λ M) :
    Tendsto (fun s => w530770 (ξ.v892529 s) (η.v892529 s)) cofinite (𝓝 (w530770 ξ η)) :=
  w560912.w265126 (L' := M.Sub Unit) (l := cofinite) w775528.ev w775528.w415611 w775528.w040380
    (fun x y => w775528.v691101 x y) ξ η

namespace w569116
variable (c c' : w569116 M) (f : ℕ)
theorem w209835 (s : OnePoint K) : (c.w034975 Λ f).v892529 s = c.v892529 (v749107 (Λ.v485831 f s)) := rfl
theorem w034041 : w530770 (c.w034975 Λ f) (c'.w034975 Λ f) = c.w545985 c' :=
  tendsto_nhds_unique (w784594 _ _)
    ((c.w915945 c').comp (Function.LeftInverse.injective (Λ.w463702 f)).tendsto_cofinite)
theorem w221622 (s : OnePoint K) (z : M.F) :
    w628217.v748064 s z (c.w034975 Λ f) = c.v748064 (w004295 (Λ.v485831 f s)) (Λ.Q f • z) / Λ.Q f := by
  have const : ∀ S, (w657597.const S).w407179 Λ f s z = w775528.v748064 s z (w775528.w220534 Λ S) := fun S => by
    rw [← w775528.w176096 s z f _ (w657597.w079396 S).1, w912438.w904939 rfl]
  have top : w775528.v748064 s z (⊤ : w775528 Λ M) = z.v463997 := by rw [← w775528.w070763, w775528.w075439, w560912.w259590]
  have step : ∀ a, w775528.v748064 s z ((c.w034975 Λ f).step a) = (c.step a).w407179 Λ f s z := fun a =>
    w775528.w176096 s z f _ (c.deg a)
  have int := w912438.w855786 c (·.w407179 Λ f s z) (by rw [const, w775528.w075439, w560912.w390320, w468558])
  rw [const, w775528.w070763] at int
  rw [w628217.v748064, w560912.w581256 (by simpa only [step] using int), w569116.v748064, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  have hQ : (Λ.Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (Λ.w955518 f).ne'
  simp only [step, top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false, w560912.w064075, sub_div, ite_div, zero_div,
    mul_div_cancel_left₀ _ hQ, w657597.w407179]
theorem w601979 : (c.w034975 Λ f).w106031 ∧ (c.w034975 Λ f).v201174 ≤ c.v201174 / Λ.Q f := by
  have le : (c.w034975 Λ f).v593690 ≤ ENNReal.ofReal (c.v201174 / Λ.Q f) := by
    rw [w569116.v201174, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((w912438.w089183 c).div_const _)
      (.of_forall fun a => div_nonneg (c.step a).w609642 (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => w775528.w107534 f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le,
    ENNReal.toReal_le_of_le_ofReal (div_nonneg c.w609642 (Λ.Q f).coe_nonneg) le⟩
end w569116
namespace w628217
variable (ξ η : w628217 Λ M) (s : OnePoint K) (z z' : M.F)
theorem w973904 {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : w569116 M, dist ξ (c.w034975 Λ f) ≤ ε ∧ dist η (c'.w034975 Λ f) ≤ ε := by
  obtain ⟨f, hf, ⟨c, hc⟩, c', hc'⟩ := ((eventually_ge_atTop f₀).and
    ((w912438.w514932 ξ hε).and (w912438.w514932 η hε))).exists
  exact ⟨f, hf, c, c', hc, hc'⟩
theorem w009029 (h : ξ.w106031) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : w569116 M, dist ξ (c.w034975 Λ f) ≤ ε ∧ c.v201174 / Λ.Q f ≤ ξ.v201174 + ε :=
  ((eventually_ge_atTop f₀).and (w912438.w960902 h hε)).exists
theorem w396319 (x : ℕ → w628217 Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.v593690 ≤ liminf (fun n => (x n).v593690) atTop :=
  le_of_forall_lt_imp_le_of_dense fun c hc => le_liminf_of_le (by isBoundedDefault)
    ((h.eventually (w912438.w148760 ξ c hc)).mono fun _ => le_of_lt)
theorem w821571 : (ξ.v892529 s).v008408 = ξ.v008408 := w560912.w311355 ..
theorem w528274 : w225675 (ξ.v892529 s) = w225675 ξ := (w560912.w023146 _ _ _ ξ ξ).2
theorem w407761 (a : ℝ≥0) : (a • ξ).v892529 s = a • ξ.v892529 s := w560912.w903514 ..
theorem w024730 : w530770 ξ η ≤ w530770 (ξ.v892529 s) (η.v892529 s) := (w560912.w023146 _ _ _ ξ η).1
theorem w348189 : dist (ξ.v892529 s) (η.v892529 s) ≤ dist ξ η :=
  ((w560912.w670827 (w775528.ev s) (w775528.w415611 s) (w775528.w040380 s)).dist_le_mul ξ η).trans_eq (by simp)
theorem w784594 : Tendsto (fun s => w530770 (ξ.v892529 s) (η.v892529 s)) cofinite (𝓝 (w530770 ξ η)) :=
  w904492.w784594 ξ η
theorem w649441 (h : w530770 (ξ.v892529 s) (η.v892529 s) ≤ w530770 ξ η) : v892529 (ξ ⊞₂ η) s = ξ.v892529 s ⊞₂ η.v892529 s :=
  w560912.w749858 _ _ _ ξ η (h.antisymm (w024730 ξ η s))
theorem w028829 (h : ∀ s, ξ.v892529 s = η.v892529 s) : ξ = η :=
  w560912.ext (funext fun a => w775528.ext fun s => congrArg (·.step a) (h s))
theorem w714518 : (w220534 Λ z).v892529 s = z := rfl
theorem w528445 : w530770 (w220534 Λ z) (w220534 Λ z') = w530770 z z' := w560912.w008466 _ _ _ w775528.w932484 z z'
theorem w591086 (a : ℝ≥0) : w220534 Λ (a • z) = a • w220534 Λ z := w560912.w903514 ..
theorem w060490 : (w220534 Λ z).v593690 = 0 := (lintegral_congr fun a => w775528.w537502 (z.step a)).trans lintegral_zero
end w628217
end w904492
end w357961
