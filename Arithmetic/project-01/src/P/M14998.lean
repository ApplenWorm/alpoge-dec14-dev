import P.M21129
import P.M92011

noncomputable section
open Filter Topology

namespace w675311.w776185

theorem w325977 : w960306 := by
  intro n N k d J G Ω D O l L P g ne
  refine ⟨_, w441309.w955998 l g.w187987.1, fun q => L (w441309.w225675 l q), L.continuous.comp_continuousOn ((w441309.w738649 l).mono Set.inter_subset_left),
    fun t m h M _ ε e => ?_⟩
  have w464246 : ∀ y ∈ D, AnalyticAt ℂ (fun y => P (y, t)) y := fun y q =>
    AnalyticAt.comp (g := P) (f := fun y => (y, t)) (g.w464246 (y, t) ⟨q, m⟩) (analyticAt_id.prod analyticAt_const)
  obtain ⟨c, c1, c2, w915672, w905775⟩ := w441309.w667821 (pj := w314679) (fun _ _ _ => rfl) l (C := v439092 (G t)) (p := fun y => P (y, t)) g.w187987.1 g.w187987.2.1 ne L
    (fun y q => (w464246 y q).continuousAt.continuousWithinAt) (fun z q => ⟨q.1, fun a a0 => ⟨smul_ne_zero a0 q.1, fun j => w441309.hom (h j) a (q.2 j)⟩⟩)
    (fun y q => ⟨(g.mem y q t m).1, (g.mem y q t m).2.1, (g.mem y q t m).2.2.1⟩) (g.w069986 t m) e.1 e.2
  refine ⟨c, c1, c2, fun x q => ?_⟩
  have r : c x ∈ D := c1 ▸ c.map_source q
  refine ⟨w915672 x, ((w905775 _ r).trans (congrArg ε (c.left_inv q))).symm, q, ?_⟩
  filter_upwards [g.w187987.2.1.mem_nhds r] with y s
  refine ⟨⟨w464246 y s, w441309.w729444 l L (w464246 y s) ?_⟩, (g.mem y s t m).1.1, w905775 y s, (g.mem y s t m).2.2.2⟩
  filter_upwards [g.w187987.2.1.mem_nhds s] with z u
  exact ⟨(g.mem z u t m).2.1, (g.mem z u t m).2.2.1⟩

end w675311.w776185
