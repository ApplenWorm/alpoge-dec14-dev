import P.M29951

open MeasureTheory
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w439130.w906888.w682013

namespace w809431

theorem w702843 (a : ℝ) (i : ℤ) : a ∈ Set.Ioc ((i : ℝ) - 1) i ↔ ⌈a⌉ = i := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]

theorem w766483 {A : v166225} {y : A.M.F} {R : ℕ} (hl : w904492.w327685 y R) {n : ℤ}
    (hn : n ∉ Finset.Ioc (-(R : ℤ)) R) : A.v957260 (y.step n) = 0 := by
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hn | hn
  · have h : y.step n = ⊤ := top_le_iff.1 (hl.2.1 ▸ y.anti (by exact_mod_cast hn))
    rw [h, v166225.w379882]
  · have h : y.step n = ⊥ := le_bot_iff.1 (hl.2.2 ▸ y.anti (by exact_mod_cast hn))
    rw [h, v166225.w978364]

theorem w076290 {A : v166225} {y : A.M.F} {R : ℕ} (hl : w904492.w327685 y R) (a : ℝ) :
    A.v957260 (y.step a) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.v957260 (y.step i)) a := by
  simp only [Set.indicator_apply, w702843, Finset.sum_ite_eq]
  rw [hl.1 a]
  split_ifs with h
  · rfl
  · exact w766483 hl h

theorem w301183 (i : ℤ) (c : ℝ) :
    ∫ a, (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => c) a = c := by
  rw [integral_indicator_const c measurableSet_Ioc, measureReal_def, Real.volume_Ioc]
  simp

end w809431

theorem w514045 : w809431 := by
  intro A y R _ hl
  have hint : ∀ i ∈ Finset.Ioc (-(R : ℤ)) R,
      Integrable ((Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.v957260 (y.step i))) :=
    fun i _ => (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  rw [v166225.D, funext (w809431.w076290 hl), integral_finsetSum _ hint]
  simp only [w809431.w301183]

end w439130.w906888.v602443.w237942
