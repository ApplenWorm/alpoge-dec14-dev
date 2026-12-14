import P.M94441

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w439130.E.v973332
open w357961 w357961.w075803 w357961.w075803.w016296 w439130.E

theorem w198815 : w635305 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := w357961.w075803.w016296.w534442 (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem w425017 : w786550 := by
  intro σ _ _ q _ Z I K π w512847 hR
  obtain ⟨E₀, J, hd, w636585, w513829⟩ := w357961.w080701.w945056 (σ → ZMod q) (I ∪ K)
  have w089572 : DependsOn E₀ ((I ∪ J : Finset v642603) : Set v642603) :=
    (w357961.w080701.w063112.w963161 w513829).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset v642603) : Set v642603) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (w512847 α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, w512847 α⟩
  have w797567 : Loc fun ω α => Z α ω % (q : ℤ) := (w357961.w080701.Loc.v361912 l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := w636585.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := w357961.w080701.w872715 w089572 hZc
    (ε := w514042 (w682678.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => w842384 q)) fun A => by
      rw [← w609340 w636585, w215416]
      have h := (abs_sub_le_iff.1 (w432948 (w682678.map fun ω α => ((E₀ ω α).val : ℤ))
        (w682678.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (w208564 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (w208564 w797567) MeasurableSet.of_discrete] at h
      simpa [v780494] using h
  have w573381 := w357961.w080701.w063112.w482408 hg w089572
  refine ⟨fun α ω => w205776 g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
        Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (w573381 fun i hi => e i (by simpa using hi)) α,
    w636585.w205776 g, (w344807 fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

end w439130.E.v973332
