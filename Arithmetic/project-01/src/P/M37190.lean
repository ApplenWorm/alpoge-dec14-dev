import P.M62199

set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped ContDiff

namespace w675311.w776185

namespace v601280
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V)

theorem w308408 {f g : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] g) : G.w544493 f y = G.w544493 g y := by
  simp only [w451715.w544493, w451715.w323049, w451715.w317159, w044465, v024928, h.fderiv_eq]

theorem w440615 (y : E n) : G.w544493 (fun _ => 0) y = 0 := by
  simp [w451715.w544493, w451715.w323049, w451715.w317159, w044465, v024928]

theorem w305471 {M : Type} [TopologicalSpace M] (c : w289150 n M) {x : M} (hx : x ∈ c.source) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 (c x), z ∈ c.target ∧ c.symm z ∈ U := by
  have h1 : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source hx)
  have h2 : U ∈ 𝓝 (c.symm (c x)) := by rwa [c.left_inv hx]
  exact (show ∀ᶠ z in 𝓝 (c x), z ∈ c.target from c.open_target.mem_nhds (c.map_source hx)).and (h1 h2)

end v601280

open v601280 in
theorem w126871 : w056416 → w361255 → w592678 := by
  intro l hC n V _ _ _ G Z
  obtain ⟨g1, g2, -⟩ := l.G2 n V G
  obtain ⟨c1, c2, w915672, w905775, -⟩ := hC n Z
  have w731638 : ∀ A B v, G.Γ B (G.Γ A v) = G.Γ (A ∘L B) v := fun A B v => by rw [g2]; rfl
  have w969539 : ∀ v, G.Γ (ContinuousLinearMap.id ℝ (E n)) v = v := fun v => by rw [g1]; rfl
  have w942729 : ∀ x : Z.M, w091285 (chartAt (E n) x) := fun x => (c1 _ (Z.w499379 x)).1
  have b : ∀ (u : Z.M → V) x (c : w289150 n Z.M), w091285 c → x ∈ c.source → u x = G.Γ (w255332 c (c x)) (G.rep u c (c x)) := by
    intro u x c hc hx
    rw [w451715.rep, w731638, (w915672 c hc _ (c.map_source hx)).1, w969539, c.left_inv hx]
  have t : ∀ (u : Z.M → V) x (c c' : w289150 n Z.M), w091285 c → x ∈ c.source → w091285 c' → x ∈ c'.source →
      G.rep u c (c x) = G.Γ (v159054 c c' (c x)) (G.rep u c' (c' x)) := by
    intro u x c c' hc hx hc' hx'
    rw [w451715.rep, w451715.rep, w731638, (w905775 c c' hc hc' x ⟨hx, hx'⟩).2.2.1, c.left_inv hx, c'.left_inv hx']
  have w589363 : ∀ (u : Z.M → V) x (c c' : w289150 n Z.M), w091285 c → x ∈ c.source → w091285 c' → x ∈ c'.source →
      ContDiffAt ℝ ∞ (G.rep u c') (c' x) → ContDiffAt ℝ ∞ (G.rep u c) (c x) ∧
        G.w544493 (G.rep u c) (c x) = G.Γ (v159054 c c' (c x)) (G.w544493 (G.rep u c') (c' x)) := by
    intro u x c c' hc hx hc' hx' h
    have e0 : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv hx)
    have e : G.rep u c =ᶠ[𝓝 (c x)] fun z => G.Γ (fderiv ℝ (c' ∘ c.symm) z) (G.rep u c' ((c' ∘ c.symm) z)) := by
      filter_upwards [w305471 c hx (c'.open_source.mem_nhds hx')] with z hz
      have := t u (c.symm z) c c' hc (c.map_target hz.1) hc' hz.2
      rw [c.right_inv hz.1] at this
      exact this
    obtain ⟨h1, h2⟩ := l.E2 n V G (G.rep u c') (c' ∘ c.symm) (c x) (w905775 c c' hc hc' x ⟨hx, hx'⟩).1 (by rw [e0]; exact h)
    refine ⟨h1.congr_of_eventuallyEq e, ?_⟩
    rw [w308408 G e, h2, e0]
    rfl
  have all : ∀ u : Z.M → V, (∀ x, ∃ c, w091285 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) →
      ∀ c, w091285 c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (G.rep u c) y := by
    intro u h c hc y hy
    obtain ⟨c', hc', hx', h'⟩ := h (c.symm y)
    have := (w589363 u _ c c' hc (c.map_target hy) hc' hx' h').1
    rwa [c.right_inv hy] at this
  have two : ∀ u : Z.M → V, (∀ x, ∃ c, w091285 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → w789560 (G.rep u) := by
    intro u h x
    refine ⟨chartAt (E n) x, Z.w499379 x, mem_chart_source _ x, ?_⟩
    filter_upwards [w305471 _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact all u h _ (w942729 x) z hz.1
  have three : ∀ u : Z.M → V, w789560 (G.rep u) → ∀ c, w091285 c → ∀ y ∈ c.target,
      ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.w069117 u) c y = G.w544493 (G.rep u c) y := by
    intro u h c hc y hy
    have ha := all u fun x => by
      obtain ⟨c', h1, h2, h3⟩ := h x
      exact ⟨c', (c1 c' h1).1, h2, h3.self_of_nhds⟩
    refine ⟨ha c hc y hy, ?_⟩
    have := (w589363 u (c.symm y) c _ hc (c.map_target hy) (w942729 _) (mem_chart_source _ _)
      (ha _ (w942729 _) _ (mem_chart_target _ _))).2
    rw [c.right_inv hy] at this
    rw [this]
    rfl
  refine ⟨fun u x => ⟨?_, fun c hc hx => ⟨b u x c hc hx, fun c' hc' hx' => t u x c c' hc hx hc' hx'⟩⟩, two,
    fun u h => ⟨two _ fun x => ⟨chartAt (E n) x, w942729 x, mem_chart_source _ x, ?_⟩, three u h⟩, fun c K f hc hK hf => ?_⟩
  · rw [w451715.rep, (c2 x).1, w969539, (chartAt (E n) x).left_inv (mem_chart_source _ x)]
  · obtain ⟨h1, h2, -⟩ := l.w926895 n V G _ _ (three u h _ (w942729 x) _ (mem_chart_target _ x)).1
    refine (h1.add h2).congr_of_eventuallyEq ?_
    filter_upwards [w305471 _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact (three u h _ (w942729 x) z hz.1).2
  · have r : ∀ y ∈ c.target, G.rep (G.ext c f) c y = f y := by
      intro y hy
      rw [w451715.rep, w451715.ext, Set.indicator_of_mem (c.map_target hy), c.right_inv hy, w731638, (w915672 c hc y hy).2.1, w969539]
    have r' : ∀ x ∈ c.source, G.rep (G.ext c f) c =ᶠ[𝓝 (c x)] f := fun x hx => by
      filter_upwards [w305471 c hx univ_mem] with z hz
      exact r z hz.1
    have w005232 : IsClosed (c.symm '' K) := (hf.1.image_of_continuousOn (c.continuousOn_symm.mono hK)).isClosed
    have z : ∀ x ∉ c.source, G.rep (G.ext c f) (chartAt (E n) x) =ᶠ[𝓝 (chartAt (E n) x x)] fun _ => 0 := by
      intro x hx
      have hx' : (c.symm '' K)ᶜ ∈ 𝓝 x := w005232.isOpen_compl.mem_nhds <| by
        rintro ⟨y, hy, rfl⟩
        exact hx (c.map_target (hK hy))
      filter_upwards [w305471 _ (mem_chart_source (E n) x) hx'] with w hw
      have : G.ext c f ((chartAt (E n) x).symm w) = 0 := by
        by_cases hs : (chartAt (E n) x).symm w ∈ c.source
        · rw [w451715.ext, Set.indicator_of_mem hs, hf.2.2 _ fun hk => hw.2 ⟨_, hk, c.left_inv hs⟩, map_zero]
        · rw [w451715.ext, Set.indicator_of_notMem hs]
      rw [w451715.rep, this, map_zero]
    have w222901 : w789560 (G.rep (G.ext c f)) := two _ fun x => by
      by_cases hx : x ∈ c.source
      · exact ⟨c, hc, hx, hf.2.1.contDiffAt.congr_of_eventuallyEq (r' x hx)⟩
      · exact ⟨_, w942729 x, mem_chart_source _ x, contDiffAt_const.congr_of_eventuallyEq (z x hx)⟩
    refine ⟨w222901, r, funext fun x => ?_⟩
    by_cases hx : x ∈ c.source
    · rw [b (G.w069117 (G.ext c f)) x c hc hx, (three _ w222901 c hc _ (c.map_source hx)).2, w308408 G (r' x hx), w451715.ext,
        Set.indicator_of_mem hx]
    · rw [w451715.w069117, w308408 G (z x hx), w440615, w451715.ext, Set.indicator_of_notMem hx]

end w675311.w776185
