module
public import P.M88671
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.AdicCompletion.Completeness

@[expose] public section

noncomputable section

namespace w387988.w623502

open Polynomial
open scoped Ring

private theorem w421460 {R : Type*} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] (f : R[X]) (a₀ : R) (h₁ : f.eval a₀ ∈ I)
    (h₂ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ I := by
  classical
  let c : ℕ → R := fun n ↦ Nat.recOn n a₀ fun _ b ↦ b - f.eval b * (f.derivative.eval b)⁻¹ʳ
  have hc : ∀ n, c (n + 1) = c n - f.eval (c n) * (f.derivative.eval (c n))⁻¹ʳ := fun _ ↦ rfl
  have w252867 : ∀ n, c n ≡ a₀ [SMOD I] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hc, sub_eq_add_neg, ← add_zero a₀]
      refine ih.add ?_
      rw [SModEq.zero, Ideal.neg_mem_iff]
      refine I.mul_mem_right _ ?_
      rw [← SModEq.zero] at h₁ ⊢
      exact (ih.eval f).trans h₁
  have hunit : ∀ n, IsUnit (f.derivative.eval (c n)) := by
    intro n
    have := isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)
    apply IsUnit.of_map (Ideal.Quotient.mk I)
    convert h₂ using 1
    exact SModEq.def.mp ((w252867 n).eval _)
  have hmem : ∀ n, f.eval (c n) ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [zero_add, pow_one]
      exact h₁
    | succ n ih =>
      rw [← taylor_eval_sub (c n), hc, sub_eq_add_neg, sub_eq_add_neg, add_neg_cancel_comm,
        eval_eq_sum, sum_over_range' _ _ _ (lt_add_of_pos_right _ zero_lt_two),
        ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_left _ _)]
      swap
      · intro i
        rw [zero_mul]
      refine Ideal.add_mem _ ?_ ?_
      · rw [← one_add_one_eq_two, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one, mul_one, mul_neg,
          mul_left_comm, Ring.mul_inverse_cancel _ (hunit n), mul_one, add_neg_cancel]
        exact Ideal.zero_mem _
      · refine Submodule.sum_mem _ fun i hi ↦ ?_
        have h2i : 2 ≤ i := (Finset.mem_Ico.mp hi).1
        have hle : n + 2 ≤ i * (n + 1) := by nlinarith only [h2i]
        refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hle ?_)
        rw [pow_mul']
        exact Ideal.pow_mem_pow ((Ideal.neg_mem_iff _).2 <| Ideal.mul_mem_right _ _ ih) _
  have w892588 : ∀ m n, m ≤ n → c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal R)] := by
    intro m n hmn
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction j with
    | zero => rw [add_zero]
    | succ j ih =>
      rw [← add_assoc, hc, ← add_zero (c m), sub_eq_add_neg]
      refine (ih (Nat.le_add_right _ _)).add ?_
      symm
      rw [SModEq.zero, Ideal.neg_mem_iff]
      refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (hmem _))
      omega
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (w892588 _ _)
  refine ⟨a, IsHausdorff.haus' (I := I) _ fun n ↦ ?_, ?_⟩
  · have han := ha n
    rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at han ⊢
    refine (han.symm.eval f).trans ?_
    rw [SModEq.zero]
    exact Ideal.pow_le_pow_right (Nat.le_succ n) (hmem _)
  · have ha₁ := ha (0 + 1)
    rw [hc, pow_one, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, sub_eq_add_neg] at ha₁
    rw [← SModEq.sub_mem, ← add_zero a₀]
    refine ha₁.symm.trans (SModEq.rfl.add ?_)
    rw [SModEq.zero, Ideal.neg_mem_iff]
    exact Ideal.mul_mem_right _ _ h₁

theorem w043094 : w302314 := by
  intro k _ g b h₀ h₁
  obtain ⟨s, hs, w718680⟩ := w421460
    (Ideal.span {PowerSeries.X}) g (PowerSeries.C b)
    (by rwa [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff])
    ((PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h₁)).map _)
  refine ⟨s, ?_, hs⟩
  rwa [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
    sub_eq_zero] at w718680

end w387988.w623502
