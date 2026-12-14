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

namespace w628217
variable (ξ η : w628217 Λ M) (s : OnePoint K) (z z' : M.F)
theorem w973904 {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : w569116 M, dist ξ (c.w034975 Λ f) ≤ ε ∧ dist η (c'.w034975 Λ f) ≤ ε :=
  ((eventually_ge_atTop f₀).and ((w912438.w514932 ξ hε).and
    (w912438.w514932 η hε))).exists.imp
      fun _ ⟨hf, ⟨c, hc⟩, c', hc'⟩ => ⟨hf, c, c', hc, hc'⟩
theorem w009029 (h : ξ.w106031) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : w569116 M, dist ξ (c.w034975 Λ f) ≤ ε ∧ c.v201174 / Λ.Q f ≤ ξ.v201174 + ε :=
  ((eventually_ge_atTop f₀).and (w912438.w960902 h hε)).exists
theorem w396319 (x : ℕ → w628217 Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.v593690 ≤ liminf (fun n => (x n).v593690) atTop :=
  le_of_forall_lt_imp_le_of_dense fun d hd =>
    le_liminf_of_le (h := (h.eventually (w912438.w148760 ξ d hd)).mono fun _ => le_of_lt)
theorem w821571 : (ξ.v892529 s).v008408 = ξ.v008408 := w560912.w311355 _ _ _ ξ
theorem w528274 : w225675 (ξ.v892529 s) = w225675 ξ := (w560912.w023146 _ _ _ ξ ξ).2
theorem w407761 (a : ℝ≥0) : (a • ξ).v892529 s = a • ξ.v892529 s := w560912.w903514 _ _ _ a ξ
theorem w024730 : w530770 ξ η ≤ w530770 (ξ.v892529 s) (η.v892529 s) := (w560912.w023146 _ _ _ ξ η).1
theorem w348189 : dist (ξ.v892529 s) (η.v892529 s) ≤ dist ξ η := by
  simpa [w628217.v892529] using (w560912.w670827 (w775528.ev s) (w775528.w415611 s) (w775528.w040380 s)).dist_le_mul ξ η
theorem w784594 : Tendsto (fun s => w530770 (ξ.v892529 s) (η.v892529 s)) cofinite (𝓝 (w530770 ξ η)) :=
  w560912.w265126 (fun s : OnePoint K => w775528.ev (Λ := Λ) (M := M) s) w775528.w415611 w775528.w040380
    w775528.v691101 ξ η
theorem w649441 (h : w530770 (ξ.v892529 s) (η.v892529 s) ≤ w530770 ξ η) : v892529 (ξ ⊞₂ η) s = ξ.v892529 s ⊞₂ η.v892529 s :=
  w560912.w749858 _ _ _ ξ η (h.antisymm (w024730 ξ η s))
theorem w028829 (h : ∀ s, ξ.v892529 s = η.v892529 s) : ξ = η :=
  w560912.ext (funext fun a => w775528.ext fun s => congrArg (w560912.step · a) (h s))
theorem w714518 : (w220534 Λ z).v892529 s = z := w560912.ext (funext fun a => (w560912.w040377 _ _ _ _ a).trans rfl)
theorem w528445 : w530770 (w220534 Λ z) (w220534 Λ z') = w530770 z z' := w560912.w008466 _ _ _ (fun a b => w775528.w932484 a b) z z'
theorem w591086 (a : ℝ≥0) : w220534 Λ (a • z) = a • w220534 Λ z := w560912.w903514 _ _ _ a z
theorem w060490 : (w220534 Λ z).v593690 = 0 :=
  (lintegral_congr fun a => w775528.w537502 (z.step a)).trans lintegral_zero
end w628217
namespace w569116
variable (c c' : w569116 M) (f : ℕ)
theorem w209835 (s : OnePoint K) : (c.w034975 Λ f).v892529 s = c.v892529 (v749107 (Λ.v485831 f s)) :=
  w560912.ext (funext fun a => (w560912.w040377 _ _ _ _ a).trans rfl)
theorem w034041 : w530770 (c.w034975 Λ f) (c'.w034975 Λ f) = c.w545985 c' := by
  have inj : Function.Injective fun s : K => Λ.up f s := fun a b e => by
    simpa [w143928.w447324] using congrArg (Λ.v485831 f) e
  have lim := (w628217.w784594 (c.w034975 Λ f) (c'.w034975 Λ f)).comp inj.tendsto_cofinite
  rw [w569116.w545985]
  refine (lim.congr fun s => ?_).limUnder_eq.symm
  simp [w209835, w143928.w447324]
  rfl
theorem w221622 (s : OnePoint K) (z : M.F) :
    w628217.v748064 s z (c.w034975 Λ f) = c.v748064 (w004295 (Λ.v485831 f s)) (Λ.Q f • z) / Λ.Q f := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := by simp [w143928.Q, Λ.q_pos.ne']
  set g := w004295 (Λ.v485831 f s)
  have e : ∀ a, (c.step a).v748064 g (Λ.Q f • z) = w775528.v748064 s z ((c.w034975 Λ f).step
      a) * Λ.Q f := fun a => by
    simp [g, w569116.w034975, w775528.w176096, w657597.w407179, hQ]
  have w220534 : ∀ a S, c.step a = w657597.const S → (w657597.const S).v748064 g (Λ.Q f • z) = Λ.Q f * w530770 (w560912.v777704
      S) z :=
    fun a S hS => by
      rw [← hS, e]
      simp [w569116.w034975, w912438.w904939 hS, w775528.w075439, mul_comm]
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  have top := (w220534 a₀ ⊤ h₀).trans (by rw [w560912.w259590])
  have bot : (w657597.const ⊥ : w657597 M).v748064 g (Λ.Q f • z) = 0 := by simp [w220534 a₁ ⊥ h₁, w560912.w390320]
  have eq : ∀ a, w775528.v748064 s z ((c.w034975 Λ f).step a) - (if a ≤ 0 then w775528.v748064 s z (⊤ : w775528 Λ M) else
      0) =
      ((c.step a).v748064 g (Λ.Q f • z) - if a ≤ 0 then (w657597.const ⊤ : w657597 M).v748064 g (Λ.Q f • z) else
          0) / Λ.Q f :=
    fun a => by
      rw [e, top, ← w775528.w070763, w775528.w075439, w560912.w259590]
      split_ifs <;> simp [sub_div, hQ]
  have int := (w912438.w855786 c (fun b => b.v748064 g (Λ.Q f • z)) bot).div_const (Λ.Q f
      : ℝ)
  rw [w628217.v748064, w560912.w581256 (int.congr (ae_of_all _ fun a => (eq a).symm)), w569116.v748064, ←
      integral_div]
  refine integral_congr_ae ((Measure.ae_ne volume 0).mono fun a (ha : a ≠ 0) => ?_)
  beta_reduce
  rw [eq, top, w560912.w064075]
  rcases ha.lt_or_gt with h | h <;> simp [h, h.le, h.not_ge, h.le.not_gt]
theorem w601979 : (c.w034975 Λ f).w106031 ∧ (c.w034975 Λ f).v201174 ≤ c.v201174 / Λ.Q f := by
  have le : (c.w034975 Λ f).v593690 ≤ ENNReal.ofReal (c.v201174 / Λ.Q f) := by
    rw [w569116.v201174, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((w912438.w089183
        c).div_const _)
      (ae_of_all _ fun a => div_nonneg (c.step a).w609642 (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => w775528.w107534 f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le, ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun a => (c.step a).w609642) (Λ.Q f).coe_nonneg) le⟩
end w569116
end w904492
end w357961
