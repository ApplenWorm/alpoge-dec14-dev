module
public import P.M80055

@[expose] public section

noncomputable section
namespace w439130.w642147.Frame.w075803
open Polynomial NumberField Height Module w439130.w642147.Frame

namespace w133642

theorem w995114 (hB : w592138) (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← hB F L ![x, 1]]
  congr 1
  funext i
  fin_cases i <;> simp

theorem w841158 {F : Type} [Field F] [NumberField F] (g : F[X]) : 0 ≤ w997543 g :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

theorem w607229 {L : Type} [Field L] {M : ℕ} (e : Fin M → L) (i : Fin M) :
    (∏ j, (X - C (e j))).eval (e i) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end w133642

open w133642 in
theorem w044485 : w133642 := by
  intro hS hC hB hM hE M hM3
  obtain ⟨A', hA'⟩ := hS M hM3
  set B := max A' 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hAB : A' ≤ B := le_max_left _ _
  refine ⟨M * B + M * Real.log 2 + B + 1, ?_⟩
  intro F _ _ f w295639 w795580 hsep h0 h1 η hη w458178 w387727
  subst w795580
  obtain ⟨L, _, _, _, e, he, hfe⟩ := hE F f w295639 hsep
  set k : ℕ := finrank F L with hk
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have w306636 : (0 : ℝ) < k := by exact_mod_cast Module.finrank_pos
  have w718289 : (finrank ℚ L : ℝ) = finrank ℚ F * k := by
    rw [hk, ← Module.finrank_mul_finrank ℚ F L]; push_cast; ring
  have w571294 : 0 ≤ η := (w841158 f).trans hη
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have w203211 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have w196661 : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  have w107972 : ∀ x : F, (∏ j, (X - C (e j))).eval (algebraMap F L x) = algebraMap F L (f.eval x) := by
    intro x; rw [← hfe, eval_map_apply]
  have w432456 : ∀ x : F, f.eval x ≠ 0 → ∀ j, e j ≠ algebraMap F L x := by
    intro x hx j hj
    have := w607229 e j
    rw [hj, w107972] at this
    exact hx ((map_eq_zero_iff _ (algebraMap F L).injective).1 this)
  have w800729 : w997543 (∏ j, (X - C (e j))) ≤ k * η := by
    rw [← hfe, (hM F L).1]; exact mul_le_mul_of_nonneg_left hη w306636.le
  have w167635 : ∀ t : F, w313817 (∏ j, (X - C (e j))) (algebraMap F L t) = k * w313817 f t := by
    intro t; rw [← hfe, (hM F L).2]
  have w660000 : w313817 (∏ j, (X - C (e j))) 0 ≤ k * η := by
    rw [← map_zero (algebraMap F L), w167635]; exact mul_le_mul_of_nonneg_left w458178 w306636.le
  have w180136 : w313817 (∏ j, (X - C (e j))) 1 ≤ k * η := by
    rw [← map_one (algebraMap F L), w167635]; exact mul_le_mul_of_nonneg_left w387727 w306636.le
  have he0 : ∀ j, e j ≠ 0 := fun j => by simpa using w432456 0 h0 j
  have he1 : ∀ j, e j ≠ 1 := fun j => by simpa using w432456 1 h1 j
  obtain ⟨hroots, w240673⟩ := hA' L e he he0 he1 (k * η) w800729 w660000 w180136
  constructor
  · intro i
    have hci := hC L e i
    rw [← hfe, coeff_map, w995114 hB] at hci
    have hsum : ∑ j, logHeight₁ (e j) ≤ f.natDegree * (A' * (finrank ℚ L + k * η)) := by
      calc ∑ j, logHeight₁ (e j) ≤ ∑ _j : Fin f.natDegree, A' * (finrank ℚ L + k * η) :=
            Finset.sum_le_sum fun j _ => hroots j
        _ = _ := by simp
    have w137697 : k * logHeight₁ (f.coeff i) ≤
        k * (f.natDegree * A' * (finrank ℚ F + η) + f.natDegree * finrank ℚ F * Real.log 2) := by
      rw [w718289] at hci hsum
      linarith
    have hc := le_of_mul_le_mul_left w137697 w306636
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η := by linarith
    have w860464 : f.natDegree * A' * (finrank ℚ F + η) ≤ f.natDegree * B * (finrank ℚ F + η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB w196661) hx
    have h2' : f.natDegree * finrank ℚ F * Real.log 2 ≤ f.natDegree * Real.log 2 * (finrank ℚ F + η) := by
      nlinarith [mul_nonneg w196661 w203211]
    nlinarith [mul_nonneg (add_nonneg hB0 zero_le_one) hx]
  · intro t ht
    have h := w240673 (algebraMap F L t) (w432456 t ht)
    rw [w995114 hB, w167635, w718289] at h
    have w137697 : k * logHeight₁ t ≤ k * (A' * (finrank ℚ F + η + w313817 f t)) := by linarith
    have hc := le_of_mul_le_mul_left w137697 w306636
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η + w313817 f t := by
      linarith [w841158 (w001743 f t), show w313817 f t = w997543 (w001743 f t) from rfl]
    have hBA : A' ≤ f.natDegree * B + f.natDegree * Real.log 2 + B + 1 := by
      nlinarith [mul_nonneg w196661 hB0, mul_nonneg w196661 w203211]
    exact hc.trans (mul_le_mul_of_nonneg_right hBA hx)

end w439130.w642147.Frame.w075803
