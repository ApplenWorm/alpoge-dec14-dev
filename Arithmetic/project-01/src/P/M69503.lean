import P.M62199
import P.M19090

noncomputable section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace w675311.w776185

theorem w151313 : w056416 → w361255 → w545398 → w047460 := by
  intro L ch w344057 n Z
  obtain ⟨m, ⟨G⟩⟩ := L.w979360 n
  obtain ⟨c1, -, w915672, w905775, -⟩ := ch n Z
  have := w384949.v186732 n
  have g := fun x => (L.w400965 n).2.1 _ (Z.pos x)
  obtain ⟨μ, a, b, h⟩ := w384949.w907786 volume (w091285 (n := n) (M := Z.M)) (fun c y => (toP c y).det * (Z.g (c.symm y)).det.re)
    (fun c s y p => mul_pos (w915672 c s y p).2.2 (g _).1) (fun x => ⟨_, (c1 _ (Z.w499379 x)).1, mem_chart_source _ x, by
      refine (w384949.w977288 fun j k => (((w344057 n _ G Z).2.2.1 _ (Z.w499379 x) _ (mem_chart_target _ x)).2.1 j k).continuousAt).congr ?_
      filter_upwards [chart_target_mem_nhds (E n) x] with y p
      rw [w646849, (((L.w400965 n).1 _ ((c1 _ (Z.w499379 x)).2 y p).1).2.2.2.2.2 _).2.2.1, Complex.re_ofReal_mul]⟩)
    fun c c' s s' x p => by
      obtain ⟨d, e, f, -⟩ := w905775 c c' s s' x p
      refine ⟨d.of_le (by exact_mod_cast le_top), ?_⟩
      change (toP c (c x)).det * (Z.g (c.symm (c x))).det.re = |(v159054 c c' (c x)).det| * ((toP c' (c' x)).det * (Z.g (c'.symm (c' x))).det.re)
      rw [f, w384949.w031447, c.left_inv p.1, c'.left_inv p.2, abs_of_pos e]
      ring
  refine ⟨μ, a, b, fun c s F hF A p q => (h c s F hF A p q).trans (congrArg _ (funext fun y => ?_))⟩
  rw [Complex.ofReal_mul, ← (g _).2.1]

end w675311.w776185
