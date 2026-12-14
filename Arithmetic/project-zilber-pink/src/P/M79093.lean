module

public import P.M47327
public import P.M24095
public import P.M99974

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem w107406 : ∀ k, 0 < (![1, 2, 3] : Fin 3 → ℝ) k := by
  intro k
  fin_cases k <;> norm_num

theorem w537859 {L : NNReal} (hL : LipschitzOnWith L w254366 (Ici 0))
    {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    ∫ t in Ioi (0 : ℝ), (w630800 t : ℂ) * Complex.exp (-s * t) =
      12 * ((∫ t in Ioi (0 : ℝ), (w254366 t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (w254366 t : ℂ) * Complex.exp (-1 * t)) / (1 - s) -
        24 * ((∫ t in Ioi (0 : ℝ), (w254366 t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (w254366 t : ℂ) * Complex.exp (-2 * t)) / (2 - s) +
        12 * ((∫ t in Ioi (0 : ℝ), (w254366 t : ℂ) * Complex.exp (-s * t)) -
          ∫ t in Ioi (0 : ℝ), (w254366 t : ℂ) * Complex.exp (-3 * t)) / (3 - s) := by
  have hsr : ∀ k, s ≠ ((![1, 2, 3] : Fin 3 → ℝ) k : ℂ) := by
    intro k hk
    have h2 := congrArg Complex.re hk
    fin_cases k <;> simp at h2 <;> linarith
  have h1 := w165440 (a := ![12, -24, 12]) w107406 hL hs hsr
  simp only [Fin.sum_univ_three] at h1
  simp only [w630800]
  rw [h1]
  simp
  ring

theorem w216163 {a k s : ℂ} (hs : k - s ≠ 0) :
    AnalyticAt ℂ (fun z : ℂ => a / (k - z)) s :=
  analyticAt_const.div (analyticAt_const.sub analyticAt_id) hs

end w883580
