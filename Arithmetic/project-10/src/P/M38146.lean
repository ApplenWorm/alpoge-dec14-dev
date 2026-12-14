module
public import P.M66928
import P.M47382
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace w387988

open Real CongruenceSubgroup

private lemma w234646 (W : WeierstrassCurve ℤ) : 1 ≤ w445573 W := by
  unfold w445573 w537826
  refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
  have hp0 : p ≠ 0 := (Nat.prime_of_mem_primeFactors hp).ne_zero
  split_ifs
  · exact pow_ne_zero 2 hp0
  · exact hp0

private lemma w822488 : log 1728 ≤ 8 := by
  have h2 := log_two_lt_d9
  have h : log 1728 ≤ log ((2 : ℝ) ^ 11) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at h
  push_cast at h
  linarith

private lemma w172702 {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M ≤ 1728 * N) :
    (M : ℝ) * (1 + log M) ^ 6 ≤ 1728 * N * (9 + log N) ^ 6 := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have w495075 : (M : ℝ) ≤ 1728 * N := by exact_mod_cast hMN
  have w260099 : 0 ≤ log (M : ℝ) := log_nonneg hM'
  have w587115 : 0 ≤ log (N : ℝ) := log_nonneg hN'
  have w463900 : log (M : ℝ) ≤ log 1728 + log N := by
    rw [← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) w495075
  have w376869 := w822488
  have hbase : 1 + log (M : ℝ) ≤ 9 + log N := by linarith
  have w462571 : (1 + log (M : ℝ)) ^ 6 ≤ (9 + log N) ^ 6 :=
    pow_le_pow_left₀ (by linarith) hbase 6
  calc (M : ℝ) * (1 + log M) ^ 6 ≤ (1728 * N) * (9 + log N) ^ 6 :=
        mul_le_mul w495075 w462571 (by positivity) (by positivity)
    _ = 1728 * N * (9 + log N) ^ 6 := by ring

private lemma w104982 {S : ℝ} (hS : 0 ≤ S) :
    S ^ (1 / 6 : ℝ) = (S ^ (1 / 12 : ℝ)) ^ 2 := by
  rw [← rpow_natCast, ← rpow_mul hS]
  norm_num

theorem w709013 (hD : w106359) (hS : w961907) : w501610 := by
  intro w351247 ε K hε w992630 hK w083233 W hΔ w159613
  obtain ⟨M, f, _, hM, hdvd, hq, _, _⟩ := w351247 W hΔ
  have w516347 : (W.map (Int.castRingHom ℂ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  obtain ⟨L, hL⟩ := w352910 _ w516347
  have w124573 : w868674 W L f := ⟨hΔ, w159613, hL, hM, hq⟩
  obtain ⟨c, D, hc, hper, w795580, w348618⟩ := hD W L M f w124573
  refine ⟨L, M, f, c, D, w124573, hdvd, hc, hper, w795580, ?_⟩
  set N := w445573 W
  have hN : 1 ≤ N := w234646 W
  have hMN : M ≤ 1728 * N := Nat.le_of_dvd (by positivity) hdvd
  have w378092 := w172702 hM hN hMN
  set S := w019674 (W.map (Int.castRingHom ℂ))
  have hS0 : 0 ≤ S := le_trans (by positivity) (le_max_left _ _)
  have w432456 := hS ε K hε w992630 hK w083233 W hΔ w159613
  have hr0 : 0 ≤ S ^ (1 / 12 : ℝ) := rpow_nonneg hS0 _
  have hsize : S ^ (1 / 6 : ℝ) ≤ w707298 ε K N ^ 2 := by
    rw [w104982 hS0]
    exact pow_le_pow_left₀ hr0 w432456 2
  calc (D : ℝ) ≤ 10 ^ 14 * M * (1 + log M) ^ 6 * S ^ (1 / 6 : ℝ) := w348618
    _ = 10 ^ 14 * ((M : ℝ) * (1 + log M) ^ 6) * S ^ (1 / 6 : ℝ) := by ring
    _ ≤ 10 ^ 14 * (1728 * N * (9 + log N) ^ 6) * w707298 ε K N ^ 2 := by
        gcongr
    _ ≤ 10 ^ 18 * N * (9 + log N) ^ 6 * w707298 ε K N ^ 2 := by
        have : 0 ≤ (N : ℝ) * (9 + log N) ^ 6 * w707298 ε K N ^ 2 := by
          have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          have : 0 ≤ log (N : ℝ) := log_nonneg this
          positivity
        nlinarith

end w387988
