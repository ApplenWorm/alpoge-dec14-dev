import P.M62199
import P.M01430

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
namespace w675311.w776185

theorem w838999 : v285448 → w906896 := by
  intro C n V _ _ _ G Z K μ hμ
  obtain ⟨w802905, -, -, -, -, -, -, w751525, w557745⟩ := C.w655658 n V G Z K
  obtain ⟨t1, t2, w823203, w748634, -⟩ := C.w033410 n V G Z
  obtain ⟨r1, -, w080042, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, w731638⟩ := C.w792351 n V G
  have w942729 : ∀ {c : w289150 n Z.M}, w660551 c → w091285 c := fun h => ((C.D1 n Z).1 _ h).1
  have tg : ∀ {c : w289150 n Z.M} {x}, x ∈ c.source → ∀ᶠ y in 𝓝 (c x), y ∈ c.target := fun {c _} h => c.open_target.mem_nhds (c.map_source h)
  have ev : ∀ {c W x}, v113175 μ c W x → ∀ᶠ y in 𝓝 (c x), G.w745287 (fun x => G.w076561 (μ x)) c y = G.w076561 (fderiv ℝ W y) ∧ G.w745287 (fun x => G.w128196 (μ x)) c y = G.w128196 (fderiv ℝ W y) :=
    fun {c _ _} h => ((tg h.2.1).and h.2.2).mono fun y q => ⟨((w823203 c h.1 y q.1).2.2.2.2.2.2.1 μ).1.trans (v575289.w342984 G q.2.2).1,
      ((w823203 c h.1 y q.1).2.2.2.2.2.2.1 μ).2.trans (v575289.w342984 G q.2.2).2⟩
  have a1 : ∀ s x, K.ι (K.w076561 μ s) x = G.w076561 (μ x) (K.ι s x) := w802905 _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, w942729 h.1, h.2.1, ((v575289.w120805 G).contDiffAt.comp _ (v575289.v460242 h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.1)⟩)
  have a2 : ∀ s x, K.ι (K.w128196 μ s) x = G.w128196 (μ x) (K.ι s x) := w802905 _ (t1 _ fun x => by
    obtain ⟨c, W, h⟩ := hμ x
    exact ⟨c, w942729 h.1, h.2.1, ((v575289.w991914 G).contDiffAt.comp _ (v575289.v460242 h.2.2.self_of_nhds.1)).congr_of_eventuallyEq ((ev h).mono fun _ q => q.2)⟩)
  have w466947 : ∀ s x, K.ι (K.P.N s) x = G.N (K.ι s x) := w802905 _ (w748634 _ List.mem_cons_self)
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : w289150 n Z.M, w660551 c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (w942729 hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (w942729 hc) hx).1.symm))
  have act : ∀ {X : K.S →L[ℂ] K.S} {a : Z.M → V →L[ℂ] V}, (∀ s x, K.ι (X s) x = a x (K.ι s x)) → ∀ s (c : w289150 n Z.M), w660551 c → ∀ y ∈ c.target,
      G.rep (K.ι (X s)) c y = G.w745287 a c y (G.rep (K.ι s) c y) := fun {X a} h s c hc y hy => by
    rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
    exact ((t2 c (w942729 hc) y hy).1 a).2.1 _
  have e1 := fun s (c : w289150 n Z.M) (hc : w660551 c) y (hy : y ∈ c.target) =>
    (C.w926895 n V G _ y ((w080042 _ ((K.range _).1 ⟨s, rfl⟩)).2 c (w942729 hc) y hy).1).2.2.2.2.2.2.2.2.2.2.2
  refine ⟨a1, a2, LinearMap.ext fun s => ext _ _ fun x => ?_, ContinuousLinearMap.ext fun s => K.inj (funext fun x => ?_), fun u v => ?_, ?_⟩
  · obtain ⟨c, W, h⟩ := hμ x
    have m := c.map_source h.2.1
    refine ⟨c, h.1, h.2.1, ?_⟩
    show G.rep (K.ι (K.w076561 μ (K.P.w199037 s))) c (c x) = G.rep (K.ι (K.P.w199037 (K.w076561 μ s))) c (c x)
    rw [act (a := fun x => G.w076561 (μ x)) a1 _ c h.1 _ m, (w557745 c _ h.1 _ m).1, (w557745 c _ h.1 _ m).1, (ev h).self_of_nhds.1, ← (e1 s c h.1 _ m W h.2.2.self_of_nhds.1).2]
    exact v575289.w632751 G (((tg h.2.1).and (ev h)).mono fun y q => by rw [act (a := fun x => G.w076561 (μ x)) a1 s c h.1 y q.1, q.2.1])
  · show K.ι (K.P.N (K.w076561 μ s) - K.w076561 μ (K.P.N s)) x = K.ι ((-2 : ℂ) • K.w076561 μ s) x
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, w466947, a1, a1, w466947]
    exact DFunLike.congr_fun (w731638 (μ x)).1 (K.ι s x)
  · rw [w751525, w751525]
    exact congrArg (integral K.μ) (funext fun x => by rw [a1, a2, (w731638 (μ x)).2.1 _ _])
  rintro ⟨w, hw⟩
  have w136914 := fun (c : w289150 n Z.M) (hc : w660551 c) y (hy : y ∈ c.target) => (w823203 c hc y hy).2.2.2.2.2.2.2.1 w
  have a3 : ∀ s x, K.ι (K.v847465 (fun x => G.w136914 (w x)) s) x = G.w136914 (w x) (K.ι s x) := w802905 _ (t1 _ fun x => by
    obtain ⟨c, h⟩ := hw x
    exact ⟨c, w942729 h.1, h.2.1, ((v575289.w009437 G).contDiffAt.comp _ h.2.2.self_of_nhds.1).congr_of_eventuallyEq ((tg h.2.1).mono (w136914 c h.1))⟩)
  refine ⟨K.v847465 fun x => G.w136914 (w x), LinearMap.ext fun s => ext _ _ fun x => ?_⟩
  generalize K.v847465 (fun x => G.w136914 (w x)) = Y at a3 ⊢
  obtain ⟨c, h⟩ := hw x
  have m := c.map_source h.2.1
  refine ⟨c, h.1, h.2.1, ?_⟩
  show G.rep (K.ι (K.w076561 μ s)) c (c x) = G.rep (K.ι (K.P.w199037 (Y s) + Y (K.P.w199037 s))) c (c x)
  have ad : ∀ u v : Z.M → V, G.rep (u + v) c (c x) = G.rep u c (c x) + G.rep v c (c x) := fun u v => map_add _ _ _
  rw [map_add, ad, act (a := fun x => G.w076561 (μ x)) a1 _ c h.1 _ m, act (a := fun x => G.w136914 (w x)) a3 _ c h.1 _ m, (w557745 c _ h.1 _ m).1, (w557745 c _ h.1 _ m).1, (ev h).self_of_nhds.1,
    w136914 c h.1 _ m, ← (e1 s c h.1 _ m _ h.2.2.self_of_nhds.1).1]
  exact congrArg (· + _) (v575289.w632751 G ((tg h.2.1).mono fun y q => by rw [act (a := fun x => G.w136914 (w x)) a3 s c h.1 y q, w136914 c h.1 y q]))
end w675311.w776185
