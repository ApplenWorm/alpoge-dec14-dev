module
public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace w883580
open w357961 w357961.w080701

theorem v873289.w558472 {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W) (hp : 3 ≤ p)
    (w743437 : w357961.w560388.v383305 p = Set.Ioo 1 (p : ℝ)) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) (w056674 : w485894 p (v036057 p γ))
    {e : w131897 → ZMod p} (he : w369767 e) : D.w173384 (v036057 p γ) e = D.w173384 γ e := by
  refine D.congr w056674 hγ he ?_
  have h1 : D.m {1} = 0 := by
    rw [D.w288990 hp]
    unfold w099946
    rw [withDensity_apply _ (measurableSet_singleton 1)]
    apply setLIntegral_measure_zero
    rw [Measure.restrict_apply (measurableSet_singleton 1)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have h2 : D.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := D.w550038.2.1
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  intro μ hμ
  simp only [Set.mem_setOf_eq] at hμ
  by_contra hc
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_compl_iff, not_or, not_not] at hc
  apply hμ
  unfold v036057
  have hm : μ ∈ Set.Ioo 1 (p : ℝ) := ⟨lt_of_le_of_ne hc.2.1 (Ne.symm hc.1), hc.2.2⟩
  rw [w743437, Set.indicator_of_mem hm]

end w883580
