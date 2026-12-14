import P.M62199
import P.M60898

open Filter Topology
open scoped ContDiff

namespace w675311.w776185

theorem w277756 : w056416 → w361255 → w737130 := by
  intro L cl n Z
  obtain ⟨h1, -, -, h3, -⟩ := cl n Z
  have h4 := fun (c c' : w289150 n Z.M) (a : w660551 c) (b : w660551 c') => h3 c c' (h1 c a).1 (h1 c' b).1
  have G := L.w400965 n
  have w942729 : ∀ c c' : w289150 n Z.M, w660551 c → w660551 c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℂ ∞ (c' ∘ c.symm) (c x) := fun c c' a b x hx => by
    have o := c.isOpen_inter_preimage_symm c'.open_source
    refine (L.w160042 _ _ (c' ∘ c.symm) _ o fun y hy => ?_).contDiffAt (o.mem_nhds ⟨c.map_source hx.1, ?_⟩)
    · have := ((h4 c c' a b (c.symm y) ⟨c.map_target hy.1, hy.2⟩).2.2.2.2.2 a b).1
      rw [c.right_inv hy.1] at this
      exact this.differentiableWithinAt
    · rw [Set.mem_preimage, c.left_inv hx.1]
      exact hx.2
  have nb : ∀ c c' : w289150 n Z.M, ∀ x ∈ c.source ∩ c'.source, ∀ p : E n → Prop, (∀ᶠ y in 𝓝 (c x), p y) →
      ∀ᶠ y in 𝓝 (c' x), ∃ x' ∈ c.source ∩ c'.source, y = c' x' ∧ p (c x') := fun c c' x hx p h => by
    rw [← c'.map_nhds_eq hx.2, eventually_map]
    filter_upwards [(c.open_source.inter c'.open_source).mem_nhds hx, (c.continuousAt hx.1).eventually h] with x' u v using ⟨x', u, rfl, v⟩
  intro c c' x a b hx hx'
  have one : ∀ μ W, v113175 μ c W x → v113175 μ c' (fun y => v159054 c c' (c (c'.symm y)) (W (c (c'.symm y)))) x := fun μ W l => by
    refine ⟨b, hx', (nb c c' x ⟨hx, hx'⟩ _ l.2.2).mono ?_⟩
    rintro _ ⟨x', m, rfl, w247127, w187560⟩
    have k := h4 c c' a b x' m
    have k' := h4 c' c b a x' ⟨m.2, m.1⟩
    obtain ⟨s, T, w864910, w277076⟩ := w525505.v387518 (w942729 c c' a b x' m) w247127 k'.1 (congrArg c (c'.left_inv m.2))
    refine ⟨s, Eq.trans ?_ (congrArg v034485 w277076).symm⟩
    have r : w225892 μ c' (c' x') = (v159054 c c' (c x') ∘L w225892 μ c (c x')) ∘L v159054 c' c (c' x') := by
      rw [w225892, w225892, c.left_inv m.1, c'.left_inv m.2, k.2.2.2.1, k'.2.2.1]
      rfl
    have w053395 := fun X => ((G.1 _ (k.2.2.2.2.2 a b).2).2.2.2.1 X).1
    have w635617 := fun X => ((G.1 _ (k'.2.2.2.2.2 b a).2).2.2.2.1 X).2
    show _ = v034485 (((1 : ℂ) • T + v159054 c c' (c x') ∘L fderiv ℝ W (c x')) ∘L v159054 c' c (c' x'))
    rw [r, w635617, w635617, (G.2.2 1 T _).1, (G.1 T w864910).2.2.2.2.1, smul_zero, zero_add, w053395, w053395, w187560]
  refine ⟨one, fun μ w l => ?_, fun Ω t => ?_, ?_⟩
  · have e : w996800 w c' =ᶠ[𝓝 (c' x)] fun y => v159054 c c' (c (c'.symm y)) (w996800 w c (c (c'.symm y))) := by
      refine (nb c c' x ⟨hx, hx'⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show w996800 w c' (c' x') = v159054 c c' (c (c'.symm (c' x'))) (w996800 w c (c (c'.symm (c' x'))))
      rw [c'.left_inv m.2, w996800, w996800, c'.left_inv m.2, c.left_inv m.1, (h4 c c' a b x' m).2.2.2.1]
      rfl
    exact ⟨b, hx', ((one μ _ l).2.2.and e.eventuallyEq_nhds).mono fun y h => ⟨h.1.1.congr_of_eventuallyEq h.2, h.1.2.trans (congrArg v034485 h.2.fderiv_eq.symm)⟩⟩
  · obtain ⟨c₁, a₁, m₁, w499379⟩ := t x
    have e : w229792 Ω c =ᶠ[𝓝 (c x)] fun y => (v511422 (v159054 c c₁ y)).det * w229792 Ω c₁ (c₁ (c.symm y)) := by
      refine (nb c₁ c x ⟨m₁, hx⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show w229792 Ω c (c x') = (v511422 (v159054 c c₁ (c x'))).det * w229792 Ω c₁ (c₁ (c.symm (c x')))
      rw [c.left_inv m.2, w229792, w229792, c.left_inv m.2, c₁.left_inv m.1, (h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.1,
        (G.1 _ ((h1 c₁ a₁).2 _ (c₁.map_source m.1)).1).2.2.1, Matrix.det_mul]
      ring
    refine ((nb c₁ c x ⟨m₁, hx⟩ _ w499379).and e.eventuallyEq_nhds).mono ?_
    rintro _ ⟨⟨x', m, rfl, d⟩, e'⟩
    have d' : DifferentiableAt ℂ (w229792 Ω c₁ ∘ c₁ ∘ c.symm) (c x') :=
      DifferentiableAt.comp (c x') (by rw [Function.comp_apply, c.left_inv m.2]; exact d) ((h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.2.2.2 a a₁).1
    exact ((w525505.w083718 (w942729 c c₁ a a₁ x' ⟨m.2, m.1⟩)).mul d').congr_of_eventuallyEq e'
  · rw [w646849, w646849, c.left_inv hx, c'.left_inv hx', (h4 c c' a b x ⟨hx, hx'⟩).2.2.1, ((G.1 _ ((h1 c' b).2 _ (c'.map_source hx')).1).2.2.2.2.2 _).1]

end w675311.w776185
