import P.M94441
import P.M66599
import P.M44795

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v973332
open w357961 w357961.w075803 w439130.E

open Classical in
theorem w063296 {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : w131897 → ∀ β, w594725.box (w β)}
    (hE : w357961.w080701.w369767 E) :
    w682678.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => w631431 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := w208564 (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [w594725.w851286]
  by_cases hx : ∀ β, x β ∈ w594725.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : w682678.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem w101481 : w610198 := by
  intro τ _ I w
  have : Nonempty (∀ β, w594725.box (w β)) := ⟨fun β => ⟨0, w594725.w839673 _⟩⟩
  obtain ⟨E, J, hd, hE, w578199⟩ := w357961.w080701.w565168.w890656 (∀ β, w594725.box (w β)) I
  refine ⟨fun β ω => (E ω β : ℤ), J, hd, fun β => ?_, w063296 hE⟩
  intro ω ω' h
  exact congrArg (fun e => ((e β : w594725.box (w β)) : ℤ)) (w578199 h)

end w439130.E.v973332
