import P.M29155
import P.M95006

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

theorem w815587 : w080765 := by
  intro sh _ X _ C k β e σ r hC h g hg
  have hρ : 0 < r / 2 := half_pos h.1
  have hρr : r / 2 ≤ r := half_le_self h.1.le
  have key := fun i => w474691.w118903 (f := w946858 (β i) (e i))
    (h := fun s => (g (σ i s) : ℝ≥0∞)) (v728938.w236005 (e i) (r / 2))
    (fun s hs => (v728938.w661765 _ _ hs.1).differentiableWithinAt)
    (fun s hs => v728938.w950975 _ (h.2.2.1 i).1 hs.1)
    (ENNReal.continuous_coe.comp_continuousOn (hg.comp ((h.2.2.1 i).2.2.1.mono (v728938.w127132 _ hρr))
      fun s hs => ((h.2.2.1 i).2.2.2 s (v728938.w127132 _ hρr hs)).1))
  have hm := (v728938.w058174 C.Δ (r / 2)).measurableSet
  rw [w474691.w375023, ← lintegral_add_compl _ hm, ← lintegral_indicator hm, ENNReal.add_lt_top,
    and_iff_left (w474691.w455539 sh hC hρ hg),
    lintegral_congr (w474691.w901344 h hρ hρr fun x => g x),
    lintegral_finsetSum _ fun i _ => (key i).1, ENNReal.sum_lt_top]
  simp only [Finset.mem_univ, forall_const, fun i => (key i).2]

end w439130.w705092.v776857
