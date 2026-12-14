module

public import P.M58295

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431.w963292

open w357961

variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w637883 {y : w560912 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ a, ∀ β ≤ a, y.step β = ⊤ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨a, ha⟩ : BddBelow (Set.range f) := (Set.finite_range f).bddBelow
  refine ⟨a, fun β hβ => top_unique ?_⟩
  rw [← y.w567275.top]
  refine iSup_le fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step c = y.step (f ⟨_, hc⟩) := (hf ⟨_, hc⟩).symm
    _ ≤ y.step β := y.w567275.anti (hβ.trans (ha ⟨⟨_, hc⟩, rfl⟩))

theorem w551254 {y : w560912 𝔏} (hy : (Set.range y.step).Finite) :
    ∃ b, ∀ β ≥ b, y.step β = ⊥ := by
  classical
  have hex : ∀ S : hy.toFinset, ∃ a, y.step a = S := fun S => hy.mem_toFinset.1 S.2
  choose f hf using hex
  obtain ⟨b, hb⟩ : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  refine ⟨b, fun β hβ => bot_unique ?_⟩
  rw [← y.w567275.bot]
  refine le_iInf fun c => ?_
  have hc : y.step c ∈ hy.toFinset := hy.mem_toFinset.2 ⟨c, rfl⟩
  calc y.step β ≤ y.step (f ⟨_, hc⟩) := y.w567275.anti ((hb ⟨⟨_, hc⟩, rfl⟩).trans hβ)
    _ = y.step c := hf ⟨_, hc⟩

theorem w023432 (y : w560912 𝔏) (S : 𝔏) : MeasurableSet (y.step ⁻¹' {S}) := by
  refine Set.OrdConnected.measurableSet ⟨fun x hx z hz c hc => ?_⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hz ⊢
  have h1 : y.step c ≤ y.step x := y.w567275.anti hc.1
  have h2 : y.step z ≤ y.step c := y.w567275.anti hc.2
  rw [hx] at h1
  rw [hz] at h2
  exact le_antisymm h1 h2

theorem w291656 {y : w560912 𝔏} (hy : (Set.range y.step).Finite) (g : 𝔏 → ℝ) :
    Measurable fun β : ℝ => g (y.step β) := by
  intro s _
  have w181343 : (fun β : ℝ => g (y.step β)) ⁻¹' s =
      ⋃ S ∈ Set.range y.step ∩ g ⁻¹' s, y.step ⁻¹' {S} := by
    ext β
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro h
      exact ⟨_, ⟨⟨β, rfl⟩, h⟩, rfl⟩
    · rintro ⟨S, ⟨-, hS⟩, rfl⟩
      exact hS
  rw [w181343]
  exact (hy.subset Set.inter_subset_left).measurableSet_biUnion fun S _ =>
    w023432 y S

theorem w670270 {y : w560912 𝔏} (hy : (Set.range y.step).Finite) {k : v.T.tow738040.X}
    (hk : v.w907786 k = 0) : Integrable fun β : ℝ => v.T.w605439 (v.w199037 (y.step β)) k.pt.1 := by
  have w532320 : v.T.tow738040.w907786 k.pt.1 = 0 := hk
  have w193338 : v.T.w605439 (v.w199037 ⊤) k.pt.1 = 0 := by
    have h := v556251.w034898 (T := v.T) (ι := Unit) k.pt.2
    rw [v556251.w972527, w532320, mul_zero] at h
    rw [v.w557385]
    exact h
  have w921339 : v.T.w605439 (v.w199037 ⊥) k.pt.1 = 0 := by
    rw [v.w422231]
    exact v556251.w753899 k.pt.2
  obtain ⟨a, ha⟩ := w637883 hy
  obtain ⟨b, hb⟩ := w551254 hy
  obtain ⟨C, hC⟩ := (hy.image fun S => |v.T.w605439 (v.w199037 S) k.pt.1|).bddAbove
  have hmeas := w291656 hy fun S => v.T.w605439 (v.w199037 S) k.pt.1
  refine Integrable.mono' (((continuous_const (y := C)).integrableOn_Icc (a := a) (b := b)).integrable_indicator
    measurableSet_Icc) hmeas.aestronglyMeasurable (Eventually.of_forall fun β => ?_)
  rw [Real.norm_eq_abs]
  by_cases hβ : β ∈ Set.Icc a b
  · rw [Set.indicator_of_mem hβ]
    exact hC ⟨y.step β, ⟨β, rfl⟩, rfl⟩
  · rw [Set.indicator_of_notMem hβ]
    rcases not_and_or.1 hβ with h | h
    · rw [ha β (le_of_lt (not_le.1 h)), w193338, abs_zero]
    · rw [hb β (le_of_lt (not_le.1 h)), w921339, abs_zero]

end w920300.w196431.w963292

