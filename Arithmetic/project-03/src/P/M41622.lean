import Mathlib

namespace w595962

open MeasureTheory

theorem w803608 {u : ℂ → ℂ} (hu : Differentiable ℂ u) {a : ℂ}
    (ha : u a ≠ 0) : ∀ᵐ x, u x ≠ 0 := by
  have han : AnalyticOnNhd ℂ u Set.univ := fun x _ => hu.analyticAt x
  rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h | h
  · exact absurd (h (Set.mem_univ a)) ha
  · have := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ)) MeasurableSet.univ h
    rwa [Measure.restrict_univ] at this

theorem w178752 {g : ℕ} :
    Differentiable ℂ fun p : ℂ × (Fin g → ℂ) => (Fin.cons p.1 p.2 : Fin (g + 1) → ℂ) := by
  rw [differentiable_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using differentiable_fst
  · simp only [Fin.cons_succ]
    fun_prop

theorem w939920 {g : ℕ} {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f) (h : f ≠ 0) :
    volume {z | f z = 0} = 0 := by
  induction g with
  | zero =>
    have : {z | f z = 0} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun z hz => h (funext fun w => ?_)
      rw [Subsingleton.elim w z]
      exact hz
    rw [this, measure_empty]
  | succ g ih =>
    obtain ⟨z, hz⟩ := Function.ne_iff.mp h
    have hF : Differentiable ℂ fun p : ℂ × (Fin g → ℂ) => f (Fin.cons p.1 p.2) :=
      hf.comp w178752
    have htail : volume {w : Fin g → ℂ | f (Fin.cons (z 0) w) = 0} = 0 := by
      refine ih (f := fun w => f (Fin.cons (z 0) w))
        (hF.comp ((differentiable_const (z 0)).prodMk differentiable_id)) ?_
      refine Function.ne_iff.mpr ⟨Fin.tail z, ?_⟩
      rw [Fin.cons_self_tail]
      exact hz
    have hm : MeasurableSet {p : ℂ × (Fin g → ℂ) | f (Fin.cons p.1 p.2) ≠ 0} :=
      (isOpen_ne_fun hF.continuous continuous_const).measurableSet
    have w728137 : ∀ᵐ p ∂(volume : Measure ℂ).prod (volume : Measure (Fin g → ℂ)),
        f (Fin.cons p.1 p.2) ≠ 0 := by
      rw [Measure.ae_prod_iff_ae_ae hm,
        Measure.ae_ae_comm (p := fun x w => f (Fin.cons x w) ≠ 0) hm]
      have h1 : ∀ᵐ w : Fin g → ℂ, f (Fin.cons (z 0) w) ≠ 0 := by
        rw [ae_iff]
        simpa only [ne_eq, not_not] using htail
      filter_upwards [h1] with w hw
      exact w803608 (u := fun x => f (Fin.cons x w))
        (hF.comp (differentiable_id.prodMk (differentiable_const w))) hw
    have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (g + 1) => ℂ)
      0).quasiMeasurePreserving.ae w728137
    rw [ae_iff] at h2
    simpa [MeasurableEquiv.piFinSuccAbove_apply, Fin.cons_self_tail] using h2

end w595962
