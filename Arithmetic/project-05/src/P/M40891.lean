module
public import P.M82328

@[expose] public section

namespace w387988

open w351061 Polynomial

theorem w850757 {s : Finset ℕ} {W : ℕ} (hs : s ⊆ Finset.range W) (i : ℕ) :
    |(∏ t ∈ s, (X + C (t : ℤ))).coeff i| ≤ ((W ^ s.card : ℕ) : ℤ) := by
  classical
  set P : ℕ[X] := ∏ t ∈ s, (X + C t) with hP
  have w428092 : P.map (Nat.castRingHom ℤ) = ∏ t ∈ s, (X + C (t : ℤ)) := by
    simp [hP, Polynomial.map_prod]
  have hcoeff : (∏ t ∈ s, (X + C (t : ℤ))).coeff i = (P.coeff i : ℤ) := by
    rw [← w428092, coeff_map]; rfl
  have hle : P.coeff i ≤ W ^ s.card := by
    have h1 : P.coeff i ≤ P.eval 1 := by
      rw [eval_eq_sum_range]
      by_cases hi : i ∈ Finset.range (P.natDegree + 1)
      · calc P.coeff i = P.coeff i * 1 ^ i := by simp
          _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * 1 ^ j :=
            Finset.single_le_sum (f := fun j => P.coeff j * 1 ^ j) (fun _ _ => Nat.zero_le _) hi
      · rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hi)]
        exact Nat.zero_le _
    have h2 : P.eval 1 = ∏ t ∈ s, (1 + t) := by simp [hP, eval_prod]
    have h3 : ∏ t ∈ s, (1 + t) ≤ W ^ s.card := by
      apply Finset.prod_le_pow_card
      intro t ht
      have := Finset.mem_range.mp (hs ht)
      omega
    omega
  rw [hcoeff, abs_of_nonneg (by positivity)]
  exact_mod_cast hle

end w387988
