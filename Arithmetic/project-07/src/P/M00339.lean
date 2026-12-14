module

public import P.M24388
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

noncomputable section
namespace w439130.w979832.w424628
open UnitAddTorus MeasureTheory

namespace v223217

theorem w422307 {d : Type*} [Fintype d] (m : d → ℤ) (t : UnitAddTorus d) :
    mFourier (-m) t = mFourier m (-t) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, fourier_apply, neg_smul, smul_neg]

theorem w555194 {d : Type*} [Fintype d] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus d)) :=
  ⟨by simp [volume_pi, Measure.pi_univ, AddCircle.measure_univ]⟩

theorem w636619 {d : Type*} [Fintype d] :
    (volume : Measure (UnitAddTorus d)).neg = volume :=
  have := w555194 (d := d)
  have : IsProbabilityMeasure (volume : Measure (UnitAddTorus d)).neg :=
    ⟨by rw [Measure.neg_apply, Set.neg_univ, measure_univ]⟩
  have : (volume : Measure (UnitAddTorus d)).neg.IsAddHaarMeasure :=
    (AddEquiv.neg (UnitAddTorus d)).isAddHaarMeasure_map volume continuous_neg continuous_neg
  Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem w800747 (I : Finset ℤ) (a : ℤ → ℂ) (t : UnitAddTorus (Fin 2)) :
    w113133 (I.image fun n => -n) a t = w113133 I (fun n => a (-n)) (-t) := by
  unfold w113133
  rw [Finset.sum_image fun x _ y _ h => neg_injective h]
  refine Finset.sum_congr rfl fun n _ => ?_
  have w573381 : (![-n, (-n) ^ 3] : Fin 2 → ℤ) = -![n, n ^ 3] := by
    ext i
    fin_cases i <;> simp [Odd.neg_pow (by decide : Odd 3)]
  rw [w573381, w422307]

end v223217

open v223217 in
theorem w231273 : v223217 := by
  intro I a
  have : (volume : Measure (UnitAddTorus (Fin 2))).IsNegInvariant := ⟨w636619⟩
  simp_rw [w800747]
  exact integral_neg_eq_self (fun t => ‖w113133 I (fun n => a (-n)) t‖ ^ 8) volume

end w439130.w979832.w424628
