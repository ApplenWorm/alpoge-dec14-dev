module

public import P.M45620

@[expose] public section

namespace w387988.w593100

open w351061 WeierstrassCurve

private lemma w145603 {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    w445573 W = w856042 W.Δ.natAbs := by
  unfold w445573 w537826 w856042
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have w057951 : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' w057951 hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma w091030 {n : ℕ} (hn : n ≠ 0) : w856042 n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

theorem w608348 : w544893 := by
  intro M hM W p hΔ hcop hN hp w692786
  by_contra w619423
  obtain ⟨-, w779513⟩ := hM W p hΔ hcop hp w692786 w619423
  rw [w145603 hcop] at hN
  have := w091030 (Int.natAbs_ne_zero.mpr hΔ)
  omega

end w387988.w593100
