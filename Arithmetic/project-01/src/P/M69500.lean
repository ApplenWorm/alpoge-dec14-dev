import P.M91970
import P.M95329

open MeasureTheory Metric Filter Topology w439130 w439130.w772194

namespace w675311
open w383840

theorem w172796 : w705132 → w958712 := fun z n Z h hh hb => by
  obtain ⟨Ω, root, a, ⟨o, -⟩, w726233, m, tb⟩ := z.w005637 n Z
  obtain ⟨-, s2, w624511⟩ := z.w364208 n 0 0 Z Fin.elim0
  obtain ⟨a', ha⟩ := w624511.exists
  have gp : ∀ a, ∀ q ∈ Z.w715738, 0 < Z.w938749 a q.1 := fun a q h =>
    pow_pos (div_pos (norm_pos_iff.2 h.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)) _
  have w995763 := fun p (hp : p ∈ Z.w715738) => tb p hp p.2 (by simpa using gp a p hp)
  obtain ⟨g, σ, hσ, dg, lim⟩ := (z.w126121 (n + 1) Ω o).2 (fun k q => h k (Fin.tail q, root q)) fun q hq => by
    obtain ⟨-, -, t, s, e, -⟩ := ha _ (m q hq).1
    have w873201 := gp a' _ (m q hq).1
    obtain ⟨r, w575353, B, hB⟩ := hb _ t s _ (mem_ball_self w873201)
    exact v807956 (o.mem_nhds hq) w726233.continuousOn (fun q hq => (m q hq).1) (s2 _ (m q hq).1 _ t s (mem_ball_self w873201) e) w873201 w575353 (fun i => hh i _ t s)
      (fun i => ((z.w126121 n _ isOpen_ball).1 _ (hh i _ t s)).2) hB
  refine ⟨fun p => g (Fin.cons p.2 p.1), σ, hσ, fun U t s => dg.comp (w953791 s.2.1) fun ξ hξ => (w995763 _ (s.2.2 ξ hξ)).1, fun p hp => ?_⟩
  have := lim.tendsto_at (w995763 p hp).1
  simpa only [(w995763 p hp).2, Fin.tail_cons] using this

end w675311
