module
public import P.M18976

@[expose] public section

noncomputable section

namespace w439130.w409989.w451509

namespace w374962

open Polynomial w351061

def w556628 (k : ℕ) : ℤ[X] := ∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1))

theorem w517166 (k : ℕ) : ((w556628 k).map (Int.castRingHom ℚ)).Separable := by
  have h : (w556628 k).map (Int.castRingHom ℚ) =
      ∏ l ∈ Finset.range k, (X - C (-((l : ℚ) + 1))) := by
    simp [w556628, Polynomial.map_prod, sub_eq_add_neg]
  rw [h, Polynomial.separable_prod_X_sub_C_iff']
  intro x _ y _ hxy
  exact_mod_cast (by linarith : (x : ℚ) = y)

theorem w292860 (k : ℕ) : (w556628 k).natDegree = k := by
  rw [w556628, Polynomial.natDegree_prod_of_monic _ _ (fun l _ => monic_X_add_C _)]
  rw [Finset.sum_congr rfl fun l _ => natDegree_X_add_C _]
  simp

theorem w834263 (n k : ℕ) :
    ∏ l ∈ Finset.range k, (n + l + 1) = ∏ m ∈ Finset.Ioc n (n + k), m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, ← add_assoc, Finset.prod_Ioc_succ_top (Nat.le_add_right n k)]

theorem w141873 (n k : ℕ) :
    (w556628 k).eval (n : ℤ) = ((∏ m ∈ Finset.Ioc n (n + k), m : ℕ) : ℤ) := by
  rw [← w834263, w556628, Polynomial.eval_prod]
  push_cast
  simp [add_assoc]

theorem w622466 (m : ℕ) : (1 : ℝ) ≤ (w856042 m : ℝ) := by
  have h : 0 < w856042 m := by
    unfold w856042
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

end w374962

open w374962

theorem w905683 : w374962 := by
  intro hCoeff R hR k hk j n hn
  have w062432 := w622466 (∏ m ∈ Finset.Ioc n (n + k), m)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rcases Nat.lt_or_ge k 2 with w053627 | w053627
  · have w578897 : (k : ℝ) = 1 := by exact_mod_cast (show k = 1 by omega)
    have hle : (n : ℝ) ^ ((k : ℝ)     - 1 - 1 / ((j : ℝ) + 1)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hn1
      have : (0 : ℝ) ≤ 1 / ((j : ℝ)   + 1) := by positivity
      linarith
    have w221876 : (0 : ℝ) ≤ R k (Nat.factorial (k + 1)) j := by positivity
    refine le_trans hle ?_
    nlinarith
  · have w143865 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hpos : 0 < ∏ m ∈ Finset.Ioc  n (n + k), m :=
      Finset.prod_pos fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
    have w107972 : (w556628 k).eval (n : ℤ) ≠ 0 := by
      rw [w141873]; exact_mod_cast hpos.ne'
    have w795580 : 2 ≤ (w556628 k).natDegree := by rw [w292860]; exact w053627
    have h := hR (w556628 k) (w517166 k) w795580 (Nat.factorial (k + 1))
      (hCoeff k) j n w143865 w107972
    rw [w141873, Int.natAbs_natCast, w292860] at h
    have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by simp
    rw [habs] at h
    have hr0 : (0 : ℝ) ≤ (w351061.w856042 (∏ m ∈ Finset.Ioc n (n + k), m) : ℝ) := by positivity
    nlinarith

end w439130.w409989.w451509
