import P.M62437
import P.M53667

noncomputable section

open NumberField Module Polynomial

namespace w439130.w705092.w564828
open v746865

namespace w442389

variable {K : Type} [Field K]

theorem v085587 (n : ℕ) (u : K) : ((C ((n : K) ^ n) + C u * X) ^ n).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  have h : ((C ((n : K) ^ n) + C u * X) ^ n).natDegree ≤ n := by
    refine natDegree_pow_le.trans ?_
    have : (C ((n : K) ^ n) + C u * X).natDegree ≤ 1 := by
      rw [add_comm]
      exact natDegree_linear_le
    simpa using Nat.mul_le_mul_left n this
  exact (degree_le_of_natDegree_le h).trans_lt (by exact_mod_cast n.lt_succ_self)

theorem w396709 (n : ℕ) (u x : K) : (v220501 n u).eval x = x ^ (n + 1) + ((n : K) ^ n + u * x) ^ n := by
  simp [v220501]

theorem w249179 {n : ℕ} (hn : 0 < n) (u x : K) (hx : (v220501 n u).eval x = 0) :
    ((n : K) ^ n + u * x) * (derivative (v220501 n u)).eval x = x ^ n * ((n + 1) * (n : K) ^ n + u * x) := by
  rw [w396709] at hx
  have hd : (derivative (v220501 n u)).eval x = (n + 1) * x ^ n + n * ((n : K) ^ n + u * x) ^ (n - 1) * u := by
    simp [v220501, derivative_pow]
  have hp : ((n : K) ^ n + u * x) * ((n : K) ^ n + u * x) ^ (n - 1) = ((n : K) ^ n + u * x) ^ n :=
    mul_pow_sub_one hn.ne' _
  rw [hd]
  linear_combination (n : K) * u * hp + (n : K) * u * hx

variable {n : ℕ} {u : K} {α : Fin (n + 1) → K}

theorem w441685 (h : v220501 n u = ∏ i, (X - C (α i))) (c : K) :
    ∏ i, (c + u * α i) = c ^ (n + 1) + (-u) ^ (n + 1) * ((n : K) ^ n - c) ^ n := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have he := w396709 n u (-c / u)
  have h₁ : u * (-c / u) = -c := by field_simp
  have h₂ : ∀ i, c + u * α i = -u * (-c / u - α i) := fun i => by linear_combination h₁
  have h₃ : c ^ (n + 1) = (-u) ^ (n + 1) * (-c / u) ^ (n + 1) := by rw [← mul_pow, neg_mul, h₁, neg_neg]
  rw [h, eval_prod, h₁, ← sub_eq_add_neg] at he
  simp only [eval_sub, eval_X, eval_C] at he
  simp only [h₂]
  rw [Finset.prod_mul_distrib, he, h₃]
  simp [mul_add]

theorem w086587 (h : v220501 n u = ∏ i, (X - C (α i))) : (∏ i, α i) ^ 2 = (((n : K) ^ n) ^ n) ^ 2 := by
  have he := w396709 n u 0
  rw [h, eval_prod] at he
  simp only [eval_sub, eval_X, eval_C, zero_sub, mul_zero, add_zero, zero_pow n.succ_ne_zero, zero_add] at he
  rw [← he, ← Finset.prod_pow, ← Finset.prod_pow]
  simp

theorem w826781 [CharZero K] (hn : 0 < n) (h : v220501 n u = ∏ i, (X - C (α i))) :
    (∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2) ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 := by
  have ha : ((n : K) ^ n) ^ (n + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne'))
  have w432456 : ∀ i, (v220501 n u).eval (α i) = 0 := fun i => by
    rw [h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have key : ∏ i, (((n : K) ^ n + u * α i) * ∏ j ∈ Finset.univ.erase i, (α i - α j)) =
      ∏ i, (α i ^ n * ((n + 1) * (n : K) ^ n + u * α i)) := Finset.prod_congr rfl fun i _ => by
    rw [← w249179 hn u _ (w432456 i), h, w395032.w804594]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, w441685 h, w441685 h, Finset.prod_pow,
    w395032.w708379, sub_self, zero_pow hn.ne', mul_zero, add_zero] at key
  have hs : ((n + 1) * (n : K) ^ n) ^ (n + 1) + (-u) ^ (n + 1) * ((n : K) ^ n - (n + 1) * (n : K) ^ n) ^ n =
      ((n : K) ^ n) ^ (n + 1) * ((n + 1) ^ (n + 1) - u ^ (n + 1)) := by
    have h₁ : (n : K) ^ n - (n + 1) * (n : K) ^ n = -(n * (n : K) ^ n) := by ring
    rw [h₁, pow_succ (-u), mul_right_comm, ← mul_pow, neg_mul_neg, mul_pow, mul_pow, mul_pow]
    ring
  rw [hs, mul_left_comm ((∏ i, α i) ^ n)] at key
  have key₂ := congrArg (· ^ 2) (mul_left_cancel₀ ha key)
  simp only [mul_pow] at key₂
  rw [← pow_mul (-1 : K), mul_comm _ 2, pow_mul (-1 : K), neg_one_sq, one_pow, one_mul, ← pow_mul (∏ i, α i),
    mul_comm n 2, pow_mul (∏ i, α i), w086587 h] at key₂
  rw [key₂]
  ring

end w442389

theorem w584938 : w860615 := by
  intro hD n F _ _ u hn
  have hm : (v220501 n u).Monic := monic_X_pow_add (w442389.v085587 n u)
  have hd : (v220501 n u).natDegree = n + 1 := by
    rw [v220501, natDegree_add_eq_left_of_degree_lt (by simpa using w442389.v085587 n u), natDegree_X_pow]
  let E := (v220501 n u).SplittingField
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨α, hα⟩ := w902006 (hm.map (algebraMap F E)) (SplittingField.splits (v220501 n u))
    (by rw [hm.natDegree_map, hd])
  have hdisc := (hD F E (v220501 n u) (n + 1) α hm.ne_zero (w421831 hm hα)).2
  rw [hm.leadingCoeff, map_one, one_pow, one_mul] at hdisc
  rw [w187608] at hα
  have hsq : (v220501 n u).discr ^ 2 = (n ^ n ^ 3 * (u ^ (n + 1) - (n + 1) ^ (n + 1))) ^ 2 := by
    apply (algebraMap F E).injective
    rw [map_pow, hdisc, w442389.w826781 hn hα]
    simp
  refine ⟨hm, hd, hsq, fun hu => ⟨E, inferInstance, inferInstance, inferInstance, α, ?_, hα⟩⟩
  have w713276 : algebraMap F E (v220501 n u).discr ≠ 0 := by
    rw [_root_.map_ne_zero, ← sq_eq_zero_iff.ne, hsq]
    exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hn.ne')) (sub_ne_zero.2 hu))
  rw [hdisc] at w713276
  refine Function.Injective.of_lt_imp_ne fun i j hij he => w713276 ?_
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_Ioi.2 hij) (by simp [he]))

end w439130.w705092.w564828
