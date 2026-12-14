module

public import P.M39365

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace w357961.w560388.w079682
variable {K : Type} [Field K] {X : Type} [w125775 : MeasurableSpace X]

structure v556251 (P : (X → K) → Prop) : Prop where
  one : P 1
  add : ∀ f g, w481656 f → w481656 g → P f → P g → P (f + g)
  mul : ∀ f g, w481656 f → w481656 g → P f → P g → P (f * g)
  smul : ∀ (c : K) f, w481656 f → P f → P (c • f)
  lim : ∀ f (g : ℕ → X → K), w481656 f → (∀ n, w481656 (g n)) → (∀ n, P (g n)) → (∀ x, ∀ᶠ n in atTop, g n x = f x) → P f

namespace v556251
variable {P : (X → K) → Prop} (h : v556251 P) {E F : Set X}
include h

theorem v665726 : P 0 := by simpa using h.smul 0 1 (w481656.const 1) h.one

theorem v774571 (hE : MeasurableSet E) (pE : P (E.indicator 1)) : P (Eᶜ.indicator 1) := by
  have simp := w481656.v371112 (K := K) hE
  have := h.add _ _ (w481656.const 1) (simp.map ((-1 : K) • ·)) h.one (h.smul (-1) _ simp pE)
  rwa [Set.indicator_compl, sub_eq_add_neg, ← neg_one_smul K]

theorem v003453 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (w567507 : P (F.indicator 1)) :
    P ((E ∩ F).indicator 1) := by
  rw [Set.inter_indicator_one]
  exact h.mul _ _ (.v371112 hE) (.v371112 hF) pE w567507

theorem v005054 (hE : MeasurableSet E) (hF : MeasurableSet F) (pE : P (E.indicator 1)) (w567507 : P (F.indicator 1)) :
    P ((E ∪ F).indicator 1) := by
  rw [← compl_compl (E ∪ F), Set.compl_union]
  exact h.v774571 (hE.compl.inter hF.compl) (h.v003453 hE.compl hF.compl (h.v774571 hE pE) (h.v774571 hF w567507))

theorem v021713 {E : ℕ → Set X} (hE : ∀ n, MeasurableSet (E n)) (pE : ∀ n, P ((E n).indicator 1)) :
    P ((⋃ n, E n).indicator 1) := by
  have w766448 : ∀ n, MeasurableSet (Set.accumulate E n) := fun n => .biUnion (Set.to_countable _) fun k _ => hE k
  refine h.lim _ (fun n => (Set.accumulate E n).indicator 1) (.v371112 (.iUnion hE)) (fun n => .v371112 (w766448 n))
    (fun n => ?_) fun x => ?_
  · induction n with
    | zero => simpa using pE 0
    | succ n ih => rw [Set.accumulate_succ]; exact h.v005054 (w766448 n) (hE _) ih (pE _)
  · by_cases hx : x ∈ ⋃ n, E n
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_accumulate.2 ⟨k, hn, hk⟩)]
    · refine .of_forall fun n => ?_
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun hn => hx (Set.accumulate_subset_iUnion n hn)]

theorem v371112 {𝒢 : Set (Set X)} (gen : w125775 = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1))
    (hE : MeasurableSet E) : P (E.indicator 1) := by
  have w766448 : ∀ {E}, MeasurableSet[.generateFrom 𝒢] E → MeasurableSet E := fun hE => gen.ge _ hE
  replace hE : MeasurableSet[.generateFrom 𝒢] E := gen.le _ hE
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC E hE _ => exact basic E hE
  | empty => simpa [Pi.zero_def] using h.v665726
  | compl E hE ih => exact h.v774571 (w766448 hE) ih
  | iUnion E hE ih => exact h.v021713 (fun n => w766448 (hE n)) ih

theorem v327114 (ind : ∀ E, MeasurableSet E → P (E.indicator 1)) {f : X → K} (hf : w481656 f) (s : Finset K) :
    P fun x => (s : Set K).indicator id (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Pi.zero_def] using h.v665726
  | insert c s hc ih =>
    have simp := w481656.v371112 (K := K) (hf.w766448 c)
    convert h.add _ _ (simp.map (c • ·)) (hf.map _) (h.smul c _ simp (ind _ (hf.w766448 c))) ih using 1
    ext x
    by_cases hx : f x = c <;> simp [Set.indicator_apply, hx, hc]

theorem all {𝒢 : Set (Set X)} (gen : w125775 = .generateFrom 𝒢) (basic : ∀ E ∈ 𝒢, P (E.indicator 1)) {f : X → K}
    (hf : w481656 f) : P f := by
  classical
  obtain ⟨c, hc⟩ := (hf.w361913.insert 0).exists_eq_range (Set.insert_nonempty _ _)
  refine h.lim f (fun n x => (((Finset.range n).image c : Finset K) : Set K).indicator id (f x)) hf
    (fun n => hf.map _) (fun n => h.v327114 (fun _ => h.v371112 gen basic) hf _) fun x => ?_
  obtain ⟨k, hk⟩ : f x ∈ Set.range c := hc ▸ Set.mem_insert_of_mem _ ⟨x, rfl⟩
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Set.indicator_of_mem (by simpa using ⟨k, hn, hk⟩) _
end v556251

theorem v556251.w084300 {P : (ℝ → K) → Prop} (h : v556251 P) {D : Set ℝ} (hD : Dense D)
    (basic : ∀ a ∈ D, P ((Set.Ici a).indicator 1)) {f : ℝ → K} (hf : w481656 f) : P f := by
  refine h.all (BorelSpace.measurable_eq.trans hD.borel_eq_generateFrom_Ico_mem) ?_ hf
  rintro _ ⟨a, ha, b, hb, -, rfl⟩
  rw [← Set.Ici_inter_Iio, ← Set.compl_Ici]
  exact h.v003453 measurableSet_Ici measurableSet_Ici.compl (basic a ha) (h.v774571 measurableSet_Ici (basic b hb))

theorem w152476 {M : w322504.{0} K} (C : w420018 X (M.Sub Unit)) {f : X → K} {g : ℕ → X → K} (hf : w481656 f)
    (hg : ∀ n, w481656 (g n)) (lim : ∀ x, ∀ᶠ n in atTop, g n x = f x) :
    Tendsto (fun n => w322504.v857391 (w571012 C (g n) - w571012 C f)) atTop (𝓝 0) := by
  have := C.fin
  have w766448 : ∀ n, MeasurableSet {x | g n x ≠ f x} := fun n => by
    simpa [Set.preimage] using ((hg n).map₂ hf (· ≠ ·)).w766448 True
  have zero := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) atTop C.ν w766448
    fun x => (lim x).mono fun n hn => by simp [hn]
  rw [measure_empty] at zero
  simp only [w908007 (hg _) hf]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp zero

end w357961.w560388.w079682
