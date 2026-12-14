import P.M94441
import P.M51753
import P.M48730

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v973332
open w357961 w357961.w075803 w439130.E

private theorem w841348 {σ : Type} (g : w354531) (Z Z' : σ → v936915) (ω : w131897) :
    (w205776 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, w060389 g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl

private theorem w850207 {σ : Type} [Fintype σ] (g : w354531) (Z Z' : σ → v936915) (π : ℝ)
    (h : w682678.real {ω | w205776 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : w932892 (w060389 g Z) Z' π := by
  unfold w932892 v780494
  have e : {ω | ∃ α, w060389 g Z α ω ≠ Z' α ω} = {ω | w205776 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} :=
    Set.ext fun ω => (w841348 g Z Z' ω).symm
  rw [e]
  exact h

theorem w187269 : w773165 := by
  intro σ _ Z Z' I π w512847 hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set v642603) := fun ω ω' e => funext fun α => w512847 α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set v642603) := fun ω ω' e => funext fun α => hZ' α e
  have m := w208564 (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := w208564 (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (v008408 Z) := w907239 m
  haveI : IsProbabilityMeasure (v008408 Z') := w907239 m'
  obtain ⟨g, hg, hoff⟩ := w080701.w872715 d d' (ε := π) fun A => by
    have := w432948 (v008408 Z) (v008408 Z') A
    unfold v008408 at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, w850207 g Z Z' π hoff⟩

theorem w719907 : w475806 := by
  intro σ _ Z Z' π w512847 hZ' hπ
  obtain ⟨g, hg⟩ := w274642 (w080701.Loc.v361912 w512847) (w080701.Loc.v361912 hZ')
  exact ⟨g, w850207 g Z Z' π (hg.trans hπ)⟩

theorem w072029 : w667539 := by
  intro σ _ Z Z' z π π' w512847 hZ'
  have m := w208564 (w080701.Loc.v361912 w512847.1)
  have m' := w208564 (w080701.Loc.v361912 hZ'.1)
  haveI : IsProbabilityMeasure (v008408 Z) := w907239 m
  haveI : IsProbabilityMeasure (v008408 Z') := w907239 m'
  have ht : w514042 (v008408 Z) (v008408 Z') ≤ π + π' := by
    refine (w460993 (v008408 Z) (Measure.pi fun α => w631431 (z α)) (v008408 Z')).trans ?_
    rw [w215416 (Measure.pi fun α => w631431 (z α)) (v008408 Z')]
    exact add_le_add w512847.2 hZ'.2
  exact w719907 Z Z' (π + π') w512847.1 hZ'.1 ht

theorem w801220 : w773895 := by
  intro X x π hX hx
  have w702372 := w700974.w373917 x
  have m0 := w208564 w702372
  have w125775 := w208564 hX.1
  haveI : IsProbabilityMeasure (w682678.map (w080701.v339805 x 0)) :=
      w907239 m0
  haveI : IsProbabilityMeasure (w682678.map X) := w907239 w125775
  obtain ⟨g, hg⟩ := w274642 w702372 hX.1
  refine ⟨g, ?_⟩
  have ht : w514042 (w682678.map (w080701.v339805 x 0)) (w682678.map X) ≤ π := by
    refine (w460993 _ (w631431 x) _).trans ?_
    rw [w215416 (w631431 x) (w682678.map X)]
    linarith [w700974.w801650 hx, hX.2]
  exact hg.trans ht

end w439130.E.v973332
