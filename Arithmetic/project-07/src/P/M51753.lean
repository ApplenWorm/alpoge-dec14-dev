import P.M94441

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v973332
open w357961 w357961.w075803 w439130.E

theorem w907239 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem w844109 {σ : Type} [Fintype σ] {Z : σ → v936915} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (v008408 Z) :=
  w907239 (w628370 l)

theorem w007733 : w813899 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := w628370 h.1
  have h1 : v008408 (Z ∘ e) = (v008408 Z).map (fun x b => x (e b)) := by
    unfold v008408
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => w631431 ((z ∘ e) b)) =
      (Measure.pi fun α => w631431 (z α)).map (fun x b => x (e b)) :=
    (w141586 (fun α => w631431 (z α)) e).symm
  rw [h1, h2]
  have := w844109 h.1
  exact (w095889 _ _ _).trans h.2

theorem w488858 : w215313 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := w628370 h.1
  have h1 : w682678.map (Z α) = (v008408 Z).map (fun x => x α) := by
    unfold v008408
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : w631431 (z α) = (Measure.pi fun α => w631431 (z α)).map (fun x => x α) :=
    ((measurePreserving_eval (fun α => w631431 (z α)) α).map_eq).symm
  rw [h1, h2]
  have := w844109 h.1
  exact (w095889 _ _ _).trans h.2

theorem w357695 : w495817 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).w205776 g, ?_⟩
  have e : v008408 (w060389 g Z) = v008408 Z := by
    have h' := Measure.map_map (μ := w682678) (w628370 h.1) (w194019 g⁻¹)
    rw [w376822] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem w821560 : w000614 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := w844109 h.1
  have := w844109 l'
  have h1 : w514042 (v008408 Z') (v008408 Z) ≤ π' := by
    refine (w634201 (w080701.Loc.v361912 l') (w080701.Loc.v361912 h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := w460993 (v008408 Z') (v008408 Z) (Measure.pi fun α => w631431 (z α))
  linarith [h.2]

end w439130.E.v973332
