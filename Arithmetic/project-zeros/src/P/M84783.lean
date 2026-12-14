module
public import P.M70446

@[expose] public section

open MeasureTheory
noncomputable section
namespace w883580.v589840
open w357961 w357961.w080701

variable {p : ℕ} [Fact p.Prime]

theorem w966305 : w099946 p Set.univ = ENNReal.ofReal (Real.log p) := by
  have h := congrArg (fun m : Measure ℝ => m Set.univ) (w357961.w080701.w910652.w134305 (p := p))
  simp only [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero] at h
  exact h

theorem w548934 : IsFiniteMeasure (w099946 p) :=
  ⟨by rw [w966305]; exact ENNReal.ofReal_lt_top⟩

theorem w955577 : (w099946 p).real Set.univ = Real.log p := by
  rw [Measure.real, w966305, ENNReal.toReal_ofReal
    (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

end w883580.v589840
