module
public import P.M29757

@[expose] public section

namespace w387988

open w351061

private theorem w974882 {m n p : ℕ} (h : w856042 m = w856042 n) (hp : p.Prime)
    (hpn : p ∣ n) (hn : n ≠ 0) : p ∣ m := by
  have hpr : p ∣ w856042 n := Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)
  exact hpr.trans (h ▸ Nat.prod_primeFactors_dvd m)

private theorem w978162 {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (h : ∀ i ≤ 2, w856042 (x + i) = w856042 (y + i)) :
    w856042 (1 * (y * (y + 2)) * (y + 1) ^ 2) ≤ y - x := by
  have hd : y - x ≠ 0 := by omega
  refine Nat.le_of_dvd (by omega) ((Finset.prod_dvd_prod_of_subset _ _ _ ?_).trans
    (Nat.prod_primeFactors_dvd (y - x)))
  intro p hp
  obtain ⟨hp, hpd, -⟩ := Nat.mem_primeFactors.1 hp
  have key : ∀ i ≤ 2, p ∣ y + i → p ∣ y - x := fun i hi hpi => by
    have := w974882 (h i hi) hp hpi (by omega)
    simpa [show y + i - (x + i) = y - x by omega] using Nat.dvd_sub hpi this
  refine Nat.mem_primeFactors.2 ⟨hp, ?_, hd⟩
  rw [one_mul, hp.dvd_mul, hp.dvd_mul] at hpd
  rcases hpd with (hpd | hpd) | hpd
  · exact key 0 (by norm_num) hpd
  · exact key 2 le_rfl hpd
  · exact key 1 (by norm_num) (hp.dvd_of_dvd_pow hpd)

theorem w099103 : w110339 := by
  intro _ K habc x y hx hxy h
  have hr := w978162 hx hxy h
  have hy : (0 : ℝ) < y := by exact_mod_cast hx.trans hxy
  have hle := habc 1 (y * (y + 2)) ((y + 1) ^ 2) one_pos
    (Nat.mul_pos (hx.trans hxy) (by omega))
    (Nat.coprime_one_left _) (by ring)
  set r : ℝ := (w856042 (1 * (y * (y + 2)) * (y + 1) ^ 2) : ℝ)
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have w932241 : r ≤ y := by
    have : (w856042 (1 * (y * (y + 2)) * (y + 1) ^ 2) : ℝ) ≤ ((y - x : ℕ) : ℝ) := by exact_mod_cast hr
    exact this.trans (by exact_mod_cast Nat.sub_le y x)
  push_cast at hle
  have hK : 0 < K := by
    by_contra hK
    have : K * r ^ (1 + 1 / 2 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hK) (Real.rpow_nonneg hr0 _)
    nlinarith
  have w462571 : (y : ℝ) ^ (1 + 1 / 2 : ℝ) = y * √y := by
    rw [Real.rpow_add hy, Real.rpow_one, Real.sqrt_eq_rpow]
  have hs := Real.sqrt_pos.2 hy
  have hsq := Real.mul_self_sqrt hy.le
  have w137697 : (y : ℝ) * y ≤ K * (y * √y) := by
    calc (y : ℝ) * y ≤ ((y : ℝ) + 1) ^ 2 := by nlinarith
      _ ≤ K * r ^ (1 + 1 / 2 : ℝ) := hle
      _ ≤ K * (y * √y) := by
        rw [← w462571]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr0 w932241 (by norm_num)) hK.le
  have hsK : √y ≤ K := by
    have : √y * (y * √y) ≤ K * (y * √y) := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  calc (y : ℝ) = √y ^ 2 := by rw [sq, hsq]
    _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsK 2

end w387988
