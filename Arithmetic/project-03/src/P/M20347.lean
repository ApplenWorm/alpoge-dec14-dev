module

public import P.M71103
import P.M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912
open w903466
variable {L : Type*} [w694147 L]

theorem w307289 {x y : w560912 L} (h : ∀ a, x.step a ≤ y.step a) : ∀ᵐ p ∂w663959 x y, p.1 ≤ p.2 := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂w663959 x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a : ℝ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      w229428, w076839, inf_eq_left.2 (h _), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge hmem.2⟩

theorem w440898 {x y : w560912 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.v463997 ≤ x.v463997) : x.v008408 = y.v008408 := by
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[w663959 x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (w811940 x y) (w495244 x y) (w307289 h)]
    refine le_antisymm (integral_mono_ae (w811940 x y) (w495244 x y) (w307289 h)) ?_
    rwa [← w858248, ← w734201]
  rw [← w687610 x y, ← w362420 x y]
  exact Measure.map_congr eq

theorem w139756 {x y z : w560912 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [w823686, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem w942824 {x y z : w560912 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.v463997 ≤ x.v463997 + y.v463997) : z.v008408 = (w663959 x y).map fun p => p.1 + p.2 := by
  rw [← w773403, w440898 (w139756 h) (by rwa [w115079])]

end w560912
end w357961
