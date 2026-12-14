module
public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial
namespace w590787

namespace Integral

theorem v481994 (k : ℕ) : (k : ℚ) ∈ (Int.castRingHom ℚ).range := ⟨k, by simp⟩

theorem w681552 {q : ℚ} {D : ℕ} (h : q.den ∣ D) :
    (D : ℚ) * q ∈ (Int.castRingHom ℚ).range := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨k * q.num, ?_⟩
  simp only [map_mul, eq_intCast, Int.cast_natCast, Nat.cast_mul]
  rw [← Rat.mul_den_eq_num]
  ring

theorem w024992 {P : ℚ[X]} {e D n : ℕ} (hP : P.natDegree ≤ e)
    (hD : ∀ j ∈ Finset.range (e + 1), (P.coeff j).den ∣ D) (hn : n ≠ 0) :
    (D : ℚ) * n ^ e * P.eval (1 / (n : ℚ)) ∈ (Int.castRingHom ℚ).range := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), Finset.mul_sum]
  refine Subring.sum_mem _ fun j hj => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h : (D : ℚ) * n ^ (j + k) * (P.coeff j * (1 / (n : ℚ)) ^ j) =
      D * P.coeff j * (n : ℚ) ^ k := by
    rw [pow_add, one_div, inv_pow]
    field_simp
  rw [h]
  exact Subring.mul_mem _ (w681552 (hD j hj))
    (Subring.pow_mem _ (v481994 n) _)

end Integral

open Integral in
theorem v950772 (R : w260135) (hm : R.Monic) : ∃ e D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n → ∀ θ : ℚ,
    R.evalEval (1 / (n : ℚ)) θ = 0 → ∃ m : ℤ, (m : ℚ) = D * n ^ e * θ := by
  let e := (Finset.range (R.natDegree + 1)).sup fun i => (R.coeff i).natDegree
  let D := ∏ i ∈ Finset.range (R.natDegree + 1), ∏ j ∈ Finset.range (e + 1),
    ((R.coeff i).coeff j).den
  refine ⟨e, D, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _,
    fun n hn θ hθ => ?_⟩
  have hcoeff : ∀ i, (D : ℚ) * n ^ e * (R.coeff i).eval (1 / (n : ℚ)) ∈
      (Int.castRingHom ℚ).range := by
    intro i
    by_cases hi : i ≤ R.natDegree
    · have w759487 : i ∈ Finset.range (R.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      exact w024992 (Finset.le_sup (f := fun i => (R.coeff i).natDegree) w759487)
        (fun j hj => (Finset.dvd_prod_of_mem _ hj).trans
          (Finset.dvd_prod_of_mem (fun i => ∏ j ∈ Finset.range (e + 1),
            ((R.coeff i).coeff j).den) w759487)) hn.ne'
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi), eval_zero, mul_zero]
      exact zero_mem _
  have hc : (D : ℚ) * n ^ e ∈ (Int.castRingHom ℚ).range :=
    Subring.mul_mem _ (v481994 D) (Subring.pow_mem _ (v481994 n) e)
  have w527694 : (R.map (evalRingHom (1 / (n : ℚ)))).Monic := hm.map _
  have hpd : (R.map (evalRingHom (1 / (n : ℚ)))).natDegree = R.natDegree := hm.natDegree_map _
  have hq : (R.map (evalRingHom (1 / (n : ℚ)))).scaleRoots ((D : ℚ) * n ^ e) ∈
      lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    refine RingHom.mem_range.mp ?_
    rw [coeff_scaleRoots, hpd, coeff_map, coe_evalRingHom]
    rcases lt_or_ge i R.natDegree with hi | hi
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hi
      rw [show R.natDegree - i = k + 1 by omega, pow_succ, mul_comm (_ ^ k), ← mul_assoc,
        mul_comm _ ((D : ℚ) * n ^ e)]
      exact Subring.mul_mem _ (hcoeff i) (Subring.pow_mem _ hc _)
    · rw [Nat.sub_eq_zero_of_le hi, pow_zero, mul_one]
      rcases eq_or_lt_of_le hi with h | h
      · rw [← h, hm.coeff_natDegree, eval_one]
        exact one_mem _
      · rw [coeff_eq_zero_of_natDegree_lt h, eval_zero]
        exact zero_mem _
  obtain ⟨z, hz, -, w172296⟩ := lifts_and_natDegree_eq_and_monic hq ((monic_scaleRoots_iff _).mpr w527694)
  have w432456 : aeval ((D : ℚ) * n ^ e * θ) z = 0 := by
    rw [aeval_def, ← eval_map, algebraMap_int_eq, hz, scaleRoots_eval_mul, map_evalRingHom_eval,
      hθ, mul_zero]
  obtain ⟨m, hm'⟩ := isInteger_of_is_root_of_monic w172296 w432456
  exact ⟨m, by simpa using hm'⟩

end w590787
end w439130.v648205.w308999
