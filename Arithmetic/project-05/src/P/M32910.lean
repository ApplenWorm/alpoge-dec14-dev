module
public import P.M29757
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Floor

public section

namespace w387988

open Filter Nat

private theorem w778271 {ε K : ℝ} (hK : w523671 ε K)
    {n m : ℕ} (h : n ! + 1 = m ^ 2) :
    (n ! : ℝ) < 4 * K ^ 2 * (((4 : ℝ) ^ (1 + ε)) ^ 2) ^ n := by
  have hm := hK n m h
  rw [mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num)] at hm
  have hsq : (n ! : ℝ) + 1 = (m : ℝ) ^ 2 := by exact_mod_cast h
  calc (n ! : ℝ) < (m : ℝ) ^ 2 := by linarith
    _ ≤ (2 * K * ((4 : ℝ) ^ (1 + ε)) ^ n) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
    _ = 4 * K ^ 2 * (((4 : ℝ) ^ (1 + ε)) ^ 2) ^ n := by ring

theorem w737595 : w042258 := by
  rintro ⟨ε, K, hK⟩
  set b : ℝ := ((4 : ℝ) ^ (1 + ε)) ^ 2
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    (FloorSemiring.tendsto_pow_div_factorial_atTop b).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (4 * K ^ 2 + 1)))
  refine ((Set.finite_Iio N).prod (Set.finite_Iic (N ! + 1))).subset ?_
  rintro ⟨n, m⟩ (h : n ! + 1 = m ^ 2)
  have hn : n < N := by
    by_contra! hle
    have hlt := hN n hle
    have hb : 0 ≤ b ^ n := by positivity
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hlt
    nlinarith [w778271 hK h]
  refine ⟨hn, ?_⟩
  calc m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
    _ = n ! + 1 := h.symm
    _ ≤ N ! + 1 := by gcongr

end w387988
