import P.M62199

noncomputable section
open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185

theorem w465675 : w623878 → w112862 := by
  intro h n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' hm hp s hs
  refine ContinuousAt.continuousWithinAt (tendsto_sub_nhds_zero_iff.1 ((isLittleO_one_iff ℝ).1
    (((h.w119529 n V G Z₀ K₀).2.2.2.2 B (𝓝 s) (fun _ => 1) fun _ => zero_le_one).1
      (fun t => v978183 (e t) (e' t) (K t).P.σ - v978183 (e s) (e' s) (K s).P.σ) fun x => ?_)))
  obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc x s hs
  obtain ⟨γ, hγ, w609581⟩ := L.metric
  have s0 : w091285 c₀ := ((h.D1 n Z₀).1 c₀ L.w069869).1
  obtain ⟨A, hA⟩ : ∃ A : E n × B → E n →L[ℝ] E n, A = fun q => fderiv ℝ (fun y => φ (y, q.2)) q.1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : E n × B → V →L[ℂ] V, M = fun q => G.Γ (A q) * G.σ (γ q) * G.Γ (Ring.inverse (A q)) := ⟨_, rfl⟩
  have key : ∀ y t, (y, t) ∈ D → IsUnit (A (y, t)) ∧ (γ (y, t)).PosDef ∧
      ∀ u, G.rep (K₀.ι (v978183 (e t) (e' t) (K t).P.σ u)) c₀ y = M (y, t) (G.rep (K₀.ι u) c₀ y) := by
    intro y t hq
    obtain ⟨hy, ht⟩ := L.sub hq
    obtain ⟨t, rfl⟩ : ∃ t' : O, t'.1 = t := ⟨⟨t, ht⟩, rfl⟩
    obtain ⟨x', hx', rfl⟩ : ∃ x' ∈ c₀.source, c₀ x' = y := ⟨_, c₀.map_target hy, c₀.right_inv hy⟩
    obtain ⟨e1, e2⟩ := L.eq t _ hq
    rw [c₀.left_inv hx'] at e1 e2
    have hd := (h.w844658 n Z₀ B O Z Φ μ 𝓢 hm t).1
    have s1 := ((h.D1 n (Z t)).1 _ (L.w499379 t)).1
    have s2 := ((h.w047994 n Z₀ (Z t) (Φ t)).1 hd).2 _ s1
    have hb : x' ∈ (v037707 (Φ t) (c t)).source := ⟨trivial, e1⟩
    have eA : v159054 c₀ (v037707 (Φ t) (c t)) (c₀ x') = A (c₀ x', t) := by
      rw [hA]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [(Continuous.prodMk_left t.1).continuousAt.preimage_mem_nhds (L.isOpen.mem_nhds hq)] with y hy
      exact (L.eq t y hy).2
    have w674330 := ((h.D1 n Z₀).2.2.2.1 _ _ s0 s2 x' ⟨hx', hb⟩).2.2.2.2.1
    have w399631 := ((h.D1 n Z₀).2.2.2.1 _ _ s2 s0 x' ⟨hb, hx'⟩).2.2.2.2.1
    rw [eA] at w674330 w399631
    have eB : Ring.inverse (A (c₀ x', t)) = v159054 (v037707 (Φ t) (c t)) c₀ (c t (Φ t x')) :=
      Ring.inverse_unit (⟨A (c₀ x', t), _, w399631, w674330⟩ : (E n →L[ℝ] E n)ˣ)
    have h3 := (h.w033410 n V G (Z t)).2.2.1 _ (L.w499379 t) _ ((c t).map_source e1)
    have eg : w646849 (Z t).g (c t) (c t (Φ t x')) = γ (c₀ x', t) := by rw [e2]; exact w609581 t _ hq
    refine ⟨⟨⟨_, _, w399631, w674330⟩, rfl⟩, eg ▸ h3.1, fun u => ?_⟩
    have := (h.w645496 n V G (Z t) (K t) Z₀ K₀ (Φ t) hd (e t) (e' t) (hp t).1 (hp t).2).2 _ _
      (h.w655658 n V G (Z t) (K t)).2.2.2.2.1 _ _ s1 s0 x' hx' e1 u
    rw [eA, h3.2.2.2.2.2.1, eg, ← eB] at this
    rw [hM]
    exact this
  have hN := L.isOpen.mem_nhds hD
  have w539986 : ContinuousAt A (c₀ x, s) := by
    rw [hA]
    exact (h.w105420 n B D φ L.isOpen L.smooth L.holo).1.continuousOn.continuousAt hN
  have hΓ := (h.G2 n V G).2.2.1.continuous
  have hσ : ContinuousAt (fun q => G.σ (γ q)) (c₀ x, s) :=
    ((h.w033410 n V G Z₀).2.2.2.2.comp hγ fun q hq => (key q.1 q.2 hq).2.1).continuousAt hN
  have hi : ContinuousAt (fun q => Ring.inverse (A q)) (c₀ x, s) := by
    obtain ⟨u, hu⟩ := (key _ _ hD).1
    exact (NormedRing.inverse_continuousAt u).comp_of_eq w539986 hu.symm
  have w406952 : ContinuousAt M (c₀ x, s) := by
    rw [hM]
    exact ((hΓ.continuousAt.comp w539986).mul hσ).mul (hΓ.continuousAt.comp hi)
  have hp2 : ContinuousAt (fun q : E n × B => (q.1, s)) (c₀ x, s) := by fun_prop
  have hM2 : Tendsto (fun q => ‖M q - M (q.1, s)‖) (𝓝 (c₀ x, s)) (𝓝 0) := by
    have : Tendsto (fun q => ‖M q - M (q.1, s)‖) (𝓝 (c₀ x, s)) (𝓝 ‖M (c₀ x, s) - M (c₀ x, s)‖) :=
      (w406952.sub (w406952.comp_of_eq hp2 rfl)).norm.tendsto
    rwa [sub_self, norm_zero] at this
  refine ⟨c₀, s0, hx, fun ε hε => ?_⟩
  rw [← nhds_prod_eq]
  filter_upwards [hM2.eventually (gt_mem_nhds hε), hN, hp2.preimage_mem_nhds hN] with q h1 h2 h3 u
  have : G.rep (K₀.ι ((v978183 (e q.2) (e' q.2) (K q.2).P.σ - v978183 (e s) (e' s) (K s).P.σ) u)) c₀ q.1 =
      (M q - M (q.1, s)) (G.rep (K₀.ι u) c₀ q.1) := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, ← (key q.1 q.2 h2).2.2 u, ← (key _ _ h3).2.2 u]
    simp only [w451715.rep, map_sub, Pi.sub_apply]
  rw [this, mul_one]
  exact ((M q - M (q.1, s)).le_opNorm _).trans (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _))

end w675311.w776185
