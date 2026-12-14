import P.M83199
import P.M60493
import P.M95203
import P.M17095
import P.M64094
import P.M89879

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w439130.w705092.w151119.w438592.v100749.w457002

open w439130.w705092.w151119 w439130.w705092.w151119.w438592.v100749.w148073

variable {D : Type} [CommRing D] [IsDomain D]

theorem w599622 (hB : w226772) (hK : v983226) {δ : ℕ} {G : w042895 D} {X : Fin 3 → D⸨X⸩}
    (hP : w747219 δ G X) {E : ℕ → w042895 D} (hE : w619216 δ X E) :
    ∀ y ∈ v110816 X, (∀ n ≤ 0, y.coeff n = 0) → y = 0 := by
  intro y hy hy0
  obtain ⟨hG, hS, h1, w966046, hX1, ρ, hρ⟩ := hP
  have hc := hρ.2.1
  have c0 : (X 0).coeff 0 = 0 := by simpa using (hc 0).1
  have c1 : (X 1).coeff 0 = 1 := by simpa using (hc 1).1
  have c2 : (X 2).coeff 0 = 0 := by simpa using (hc 2).1
  have hreg : v024771 X y := (((hB δ D G hG).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, e1⟩, ⟨N', H', w837062, e2⟩⟩ :=
    (w438592.v100749.w171993.v063466 c0 c1 c2 y).mp hreg
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases hn.lt_or_eq with h | h
    · exact (hc 2).2 n h
    · rw [h]; exact c2
  obtain ⟨w795580, hu, hw, ht⟩ := hE (N + N')
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) w795580
  have hyR : y ∈ (aeval X : w042895 D →ₐ[D] D⸨X⸩).range := by
    refine w438592.v100749.w022673.w287316 w966046 hX1 hz (N := N) (M := N + N' + 1) (by omega)
      ⟨E (N + N'), rfl⟩ hu hw ht (fun n hn => hy0 n hn.le) ⟨H, e1.symm⟩ ?_
    refine ⟨H' * MvPolynomial.X 2 ^ (N + 1), ?_⟩
    show aeval X (H' * MvPolynomial.X 2 ^ (N + 1)) = _
    rw [map_mul, map_pow, aeval_X, ← e2, mul_assoc, ← pow_add]
    congr 2
    omega
  obtain ⟨K, w282871⟩ := hyR
  have w169777 : aeval X K = y := w282871
  have w515419 := v786488 (F := K) (D := K.totalDegree) le_rfl
  obtain ⟨Q, K0, hK0, w492196, w000213⟩ := w438592.v100749.w566998.w616728 hδ hG h1 w515419
  obtain ⟨Q', H0, w152520, w801085, w918774⟩ := w438592.v100749.w566998.w616728 hδ hG h1 hH
  have hGX : aeval X G = 0 := hρ.1
  have vK : aeval X K0 = y := by
    have := congrArg (aeval X) w000213
    rw [w631035 hX1, map_add, map_mul, hGX, zero_mul, zero_add] at this
    rw [← this, w169777]
  have w952840 : aeval X H0 = aeval X H := by
    have := congrArg (aeval X) w918774
    rw [map_add, map_mul, hGX, zero_mul, zero_add] at this
    exact this.symm
  set w109557 := K.totalDegree
  set F : w042895 D := MvPolynomial.X 0 ^ N * K0 - MvPolynomial.X 1 ^ w109557 * H0 with w517647
  have w023467 : F.IsHomogeneous (N + w109557) := by
    refine ((isHomogeneous_X_pow 0 N).mul hK0).sub ?_
    rw [add_comm]
    exact (isHomogeneous_X_pow 1 w109557).mul w152520
  have w995398 : degreeOf 2 F < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le 2 _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact w492196
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact w801085
  have hF0 : aeval X F = 0 := by
    rw [w517647, map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, vK, w952840, ← e1, hX1, one_pow,
      one_mul, mul_comm, sub_self]
  have w164261 := w438592.v100749.w488337.v567804 hK ⟨hG, hS, h1, w966046, hX1, ρ, hρ⟩ w023467 w995398 hF0
  have w214820 : MvPolynomial.X 0 ^ N * K0 = MvPolynomial.X 1 ^ w109557 * H0 := sub_eq_zero.mp w164261
  have hsupp : ∀ m ∈ K0.support, m = Finsupp.single 1 w109557 := by
    intro m hm
    have w713276 : (MvPolynomial.X 0 ^ N * K0).coeff (Finsupp.single 0 N + m) ≠ 0 := by
      rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp hm
    rw [w214820, X_pow_eq_monomial, coeff_monomial_mul'] at w713276
    split_ifs at w713276 with hle
    · have hdm : m 0 + m 1 + m 2 = w109557 := by
        have := hK0 (mem_support_iff.mp hm)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
      have w399561 := Finsupp.le_def.mp hle 1
      simp at w399561
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl w713276
  have w279766 : K0 = monomial (Finsupp.single 1 w109557) (K0.coeff (Finsupp.single 1 w109557)) := by
    ext m
    rw [coeff_monomial]
    split_ifs with h
    · rw [h]
    · by_contra w713276
      exact h (hsupp m (mem_support_iff.mpr w713276)).symm
  have hyc : y = algebraMap D D⸨X⸩ (K0.coeff (Finsupp.single 1 w109557)) := by
    rw [← vK]
    conv_lhs => rw [w279766]
    rw [aeval_monomial, Finsupp.prod_single_index (by simp), hX1, one_pow, mul_one]
  have hc0 : K0.coeff (Finsupp.single 1 w109557) = 0 := by
    have := hy0 0 le_rfl
    rw [hyc, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
    simpa using this
  rw [hyc, hc0, map_zero]

end w439130.w705092.w151119.w438592.v100749.w457002
