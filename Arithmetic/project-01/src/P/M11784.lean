import P.M99754

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w439130.w906888.v602443.w514021
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w504114

theorem w789196 {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ = (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem w647450 (A : v166225) {k : ℕ} (E : A.B.w494126 k) {p : A.F × A.F} (hp : E.w932892 p) (a : ℝ) :
    A.v957260 ((E.v892529 p).step a) = ∑ j ∈ Finset.range (2 * E.w492462),
      (Set.Ioc ((E.w492462 : ℝ) - j - 1) (E.w492462 - j)).indicator
        (fun _ => A.v957260 ((E.w915440 (j + 1)).map (w781849 p (j + 1)))) a := by
  rw [E.w542641 hp]
  simp only [Set.indicator_apply, w789196]
  have hidx : E.v498322 a = ((E.w492462 : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.v498322 a = e at hidx ⊢
  by_cases h1 : (E.w492462 : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), v747052.Sub.w791961 (E.w915440 0) ⊥, v747052.Sub.v985778,
      A.w978364]
  by_cases h2 : ⌈a⌉ ≤ -(E.w492462 : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega), E.w254140 hp (by omega), A.w379882]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega), ite_eq_left (by omega)]

end w504114

open w504114 in
theorem w419094 : w504114 := by
  intro A k E p hp
  rw [v166225.D, funext (w647450 A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end w439130.w906888.v602443.w514021
