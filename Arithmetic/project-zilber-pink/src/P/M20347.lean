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
  have hq : ∀ q : ℚ, w663959 x y (Ici (q : ℝ) ×ˢ Iio (q : ℝ)) = 0 := fun q => by
    rw [← measureReal_eq_zero_iff (measure_ne_top _ _), w700196, w919496.w644840 (h q)]
  rw [ae_iff]
  refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null hq)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, mem_prod.2 ⟨h2.le, h1⟩⟩

theorem w440898 {x y : w560912 L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.v463997 ≤ x.v463997) :
    x.v008408 = y.v008408 := by
  have hle : ∀ᵐ p ∂w663959 x y, 0 ≤ p.2 - p.1 := (w307289 h).mono fun p hp => sub_nonneg.2 hp
  have hi : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (w663959 x y) :=
    (w495244 x y).sub (w811940 x y)
  have h0 : ∫ p, (p.2 - p.1) ∂w663959 x y = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hle)
    rw [integral_sub (w495244 x y) (w811940 x y), ← w858248, ← w734201]
    linarith
  have he := (integral_eq_zero_iff_of_nonneg_ae hle hi).1 h0
  rw [← w687610 x y, ← w362420 x y]
  exact Measure.map_congr (he.mono fun p hp => by simpa [sub_eq_zero, eq_comm] using hp)

theorem w139756 {x y z : w560912 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) (c : ℝ) :
    (x ⊞₂ y).step c ≤ z.step c := by
  rw [w823686, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem w942824 {x y z : w560912 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.v463997 ≤ x.v463997 + y.v463997) : z.v008408 = (w663959 x y).map fun p => p.1 + p.2 := by
  rw [← w773403]
  exact (w440898 (w139756 h) (by rwa [w115079])).symm

end w560912
end w357961
