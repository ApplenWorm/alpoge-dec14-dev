import P.M57049
import P.M67010

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.Ab
open Matrix Complex Filter Topology Metric
open w581521.v783488 (w122178)
variable {D : w063846} (c : w122178 D) {y : w295602 D.n ℝ} {f : w585939 D}

theorem w480027 (hc : Lie.w725101) (ce : Lie.w264051) (w130284 : v783488.w832119) : w599659 := fun D => by
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨G, h⟩ := w234091.Ab.v099498 c hc ce w964983.P.w350410
  rw [c.op.2.2.2.2] at h
  exact ⟨⟨c, G, h⟩⟩

theorem w538269 (h : y ∈ D.X) : Tendsto c.pt (𝓝 (c.cd y)) (𝓝[D.X] y) :=
  let ⟨a, b, _⟩ := c.bij.2 y h
  tendsto_nhdsWithin_iff.2 ⟨(c.w464246.1 _ a).continuousAt.tendsto.mono_right (congrArg 𝓝 b).le,
    (c.op.1.eventually_mem a).mono fun v w573381 => (c.bij.1 v w573381).1⟩
theorem w889202 (h : y ∈ D.X) {p : w295602 D.n ℝ → Prop} : (∀ᶠ x in 𝓝[D.X] y, p x) ↔ ∀ᶠ v in 𝓝 (c.cd y), p (c.pt v) :=
  ⟨fun a => (w538269 c h).eventually a, fun a => (((c.w464246.2 y h).tendsto.eventually a).and self_mem_nhdsWithin).mono
    fun x b => (congrArg p (c.bij.2 x b.2).2.1).mp b.1⟩
theorem w821142 (h : y ∈ D.X) : w608761 D f y ↔ AnalyticAt ℂ (fun v => f (c.pt v)) (c.cd y) := by
  obtain ⟨F, -, hF⟩ := v783488.w309628.left c
  obtain ⟨a, -, b⟩ := c.bij.2 y h
  exact ⟨fun ⟨φ, p, q⟩ => (p.comp_of_eq (v783488.w690583.v957874 c.B.mulVecLin _) b).congr
      ((((w889202 c h).1 q).and (c.op.1.eventually_mem a)).mono fun v e => (e.1.trans (congrArg φ (v783488.w309628.w929001 c e.2))).symm),
    fun p => ⟨fun ξ => f (c.pt (F ξ)), p.comp_of_eq (v783488.w690583.v957874 F _) (hF y h), eventually_mem_nhdsWithin.mono
      fun x e => congrArg f ((congrArg c.pt (hF x e)).trans (c.bij.2 x e).2.1).symm⟩⟩

theorem v202846 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : E → ℂ} {v : E} (a : AnalyticAt ℂ F v)
    (b : AnalyticAt ℂ G v) (h : ∀ᶠ w in 𝓝 v, F w * G w = 0) : F =ᶠ[𝓝 v] 0 ∨ G =ᶠ[𝓝 v] 0 := by
  obtain ⟨r, p, s⟩ := Metric.mem_nhds_iff.1 (a.eventually_analyticAt.and (b.eventually_analyticAt.and h))
  refine or_iff_not_imp_left.2 fun z => ?_
  obtain ⟨w, w247127, w187560⟩ := ((not_eventually.1 z).and_eventually (ball_mem_nhds v p)).exists
  exact (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun u e => (s e).2.1) (convex_ball v r).isPreconnected w187560
    ((((s w187560).1.continuousAt.eventually_ne w247127).and (isOpen_ball.eventually_mem w187560)).mono
      fun u e => (mul_eq_zero.1 (s e.2).2.2).resolve_left e.1)).eventuallyEq_of_mem (ball_mem_nhds v p)

theorem w979629 (w130284 : v783488.w832119) (w457948 : v783488.v824674) : w291498 := fun D f => by
  obtain ⟨c, -⟩ := w130284 D
  obtain ⟨-, -, -, -, m⟩ := w457948 D c
  refine ⟨(m f).trans ⟨fun a y h => (w821142 c h).2 (a _ (c.bij.2 y h).1), fun a v h =>
      (congrArg _ (c.bij.1 v h).2).mp ((w821142 c (c.bij.1 v h).1).1 (a _ (c.bij.1 v h).1))⟩, fun y h a => ?_,
    fun g S o p a y h e x hx => ?_⟩
  · have a := (w821142 c h).1 a
    exact ⟨(a.continuousAt.comp_continuousWithinAt (c.w464246.2 y h)).congr (fun x e => congrArg f (c.bij.2 x e).2.1.symm)
        (congrArg f (c.bij.2 y h).2.1.symm),
      (((c.w464246.2 y h).tendsto.eventually a.eventually_analyticAt).and self_mem_nhdsWithin).mono
        fun x e => (w821142 c e.2).2 e.1, fun g b e => (v202846 a ((w821142 c h).1 b) ((w889202 c h).1 e)).imp
          (w889202 c h (p := fun x => f x = 0)).2 (w889202 c h (p := fun x => g x = 0)).2⟩
  · have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := fun v => f (c.pt v)) (g := fun v => g (c.pt v))
      (by rintro _ ⟨x, b, rfl⟩; exact (w821142 c (o x b).1).1 (a x b).1)
      (by rintro _ ⟨x, b, rfl⟩; exact (w821142 c (o x b).1).1 (a x b).2)
      (p.image c.cd (c.w464246.2.mono fun x b => (o x b).1)) ⟨y, h, rfl⟩ ((w889202 c (o y h).1).1 e) ⟨x, hx, rfl⟩
    simpa only [(c.bij.2 x (o x hx).1).2.1] using this

end w581521.w240050.Ab
