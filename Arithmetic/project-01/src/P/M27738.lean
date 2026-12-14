import P.M89617

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w935062

theorem w681185 (N : ℤ) : (w353126.v272779 N).det = 1 := by
  simp [w353126.v272779, Matrix.det_fin_two_of]

theorem w102778 {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) : v232916 (w353126.v272779 N) ≤ H := by
  unfold v232916
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [w353126.v272779]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem w805585 {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) :
    Pairwise fun v w => w837720 F (w353126.v272779 (N v)) 0 0 * w837720 F (w353126.v272779 (N w)) 0 1 ≠
      w837720 F (w353126.v272779 (N v)) 0 1 * w837720 F (w353126.v272779 (N w)) 0 0 := by
  intro v w hvw h
  simp [w353126.v272779, w837720] at h
  exact hvw (hN h).symm

end w935062

open w935062 in
theorem w101694 : w935062 := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => w837720 A.F (w353126.v272779 (N v))
                  det := fun v => by rw [← Int.cast_det, w681185, Int.cast_one]; exact one_ne_zero
                  w560302 := w805585 hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  w858857 := fun v => w353126.v272779 (N v)
                  cast := fun _ => rfl
                  one := fun v => w681185 (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => w102778 (hle v) hH }
           w858857 := fun _ => rfl
           w501155 := fun _ => rfl
           range := fun _ => rfl
           w634693 := rfl
           inj := hN
           le := hle }⟩

end w439130.w906888.v602443
