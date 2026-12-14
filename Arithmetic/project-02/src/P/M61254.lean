import P.M15797
import P.M60780
import P.M71265
import P.M50931
import P.M96282

noncomputable section

open scoped LaurentSeries
open PowerSeries Finset
open HahnSeries (single)

namespace w439130.w705092.w541206.v228379

open w031966 w001075 w897676 w644346

private theorem w611142 (k x : ℕ) : x ≤ ex^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans ?_
    unfold ex
    exact (Nat.le_add_right _ 2).trans (Nat.le_self_pow (by omega) _)

theorem w008824 : w000697 := by
  intro hS _ R _ ν a s t y z Φ ha w994966 hat w563615 w301836 hΦ w412930 hy hz
  obtain ⟨W, V, hWV, w537358, w546108, w520115⟩ := w654313 hΦ
  have hΦs : w575226 (1 : Rˣ)⁻¹ Φ.symm := (((hS.w700253 R).2 1).2 Φ hΦ).1
  have w523213 : ∀ m < -(a : ℤ), (single (-(a : ℤ)) (1 : R) : R⸨X⸩).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_single_of_ne hm.ne]
  have hy' := hΦs (-(a : ℤ)) _ w523213
  rw [← w412930, AlgEquiv.symm_apply_apply] at hy'
  obtain ⟨w583994, hya⟩ := hy'
  simp only [inv_one, one_zpow, Units.val_one, one_mul] at hya
  set E : PowerSeries R := PowerSeries.mk fun k => y.coeff ((k : ℤ) - a) with w730890
  have w716559 : y = single (-(a : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ R E := by
    ext m
    rw [w247384]
    split_ifs with hm
    · rw [w730890, PowerSeries.coeff_mk]
      congr 1
      omega
    · exact w583994 m (by omega)
  have w686179 : single (a : ℤ) 1 * y = HahnSeries.ofPowerSeries ℤ R E := by
    rw [w716559, ← mul_assoc, HahnSeries.single_mul_single]
    simp
  have w028989 : Φ (HahnSeries.ofPowerSeries ℤ R E) = HahnSeries.ofPowerSeries ℤ R (W ^ a) := by
    rw [← w686179, map_mul, w546108 a, w412930, mul_right_comm, HahnSeries.single_mul_single]
    simp
  have heq : ∀ n, coeff n (W ^ a) = coeff n (∑ k ∈ range (n + 1), C (coeff k E) * (X * W) ^ k) := fun n => by
    rw [← w197857 hΦ w546108 E n, w028989, HahnSeries.ofPowerSeries_apply_coeff]
  have hE : ∀ k, ν (coeff k E) ≤ 2 ^ (s * (s + 1)) * ((2 : ℝ) ^ s) ^ k := by
    intro k
    rw [w730890, PowerSeries.coeff_mk]
    have h1 := hy.2 (k + s - a)
    have hcast : (((k + s - a : ℕ) : ℤ) - s) = (k : ℤ) - a := by omega
    rw [hcast] at h1
    refine h1.trans ?_
    rw [← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have : k + s - a + 1 ≤ (s + 1) + k := by omega
    calc s * (k + s - a + 1) ≤ s * ((s + 1) + k) := Nat.mul_le_mul_left _ this
      _ = s * (s + 1) + s * k := by ring
  have w857782 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have w432456 := w062536 ν w563615 ha hat w301836 w857782 (one_le_pow₀ (by norm_num)) w857782 w537358 hE heq
  set K : ℝ := 32 * a ^ 2 * ((2 : ℝ) ^ s) ^ 2 * 2 ^ (s * (s + 1)) * 2 ^ s with w423438
  have hK : 0 < K := by positivity
  have w700477 := w655699 ν w563615 (r := 1 / K) (by positivity) hWV w537358 w432456
  have hsS : s ≤ ex^[6] s := w611142 6 s
  have w643576 := (hΦ (-(s : ℤ)) z hz.1).1
  refine ⟨fun n hn => w643576 n (by omega), fun w => ?_⟩
  by_cases hm : (w : ℤ) - (ex^[6] s : ℕ) < -(s : ℤ)
  · rw [w643576 _ hm, map_zero]
    positivity
  replace hm := not_lt.mp hm
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (w : ℤ) - (ex^[6] s : ℕ) = (p : ℤ) - s := ⟨((w : ℤ) - (ex^[6] s : ℕ) + s).toNat, by omega⟩
  have w683248 : p ≤ w := by omega
  rw [w932025 hΦ z hz.1 (lt_add_one _), hp]
  have w094173 : ∑ n ∈ Ico (-(s : ℤ)) ((p : ℤ) - s + 1), z.coeff n * (Φ (single n 1)).coeff ((p : ℤ) - s) =
      ∑ q ∈ range (p + 1), z.coeff ((q : ℤ) - s) * (Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s) := by
    symm
    refine Finset.sum_nbij' (fun q : ℕ => (q : ℤ) - s) (fun n => (n + s).toNat) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [mem_range, mem_Ico] at hq ⊢
      omega
    · intro n hn
      simp only [mem_range, mem_Ico] at hn ⊢
      omega
    · intro q _
      simp
    · intro n hn
      simp only [mem_Ico] at hn
      omega
    · intro q _
      rfl
  have w220495 : ∀ q ≤ p, ν ((Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s)) ≤ 2 ^ (q + s) * K ^ (p - q) := by
    intro q hq
    have w462571 : ∀ j ≤ q + s, ∀ P : PowerSeries R, (∀ n, ν (coeff n P) ≤ 2 ^ j / (1 / K) ^ n) →
        ν (coeff (p - q) P) ≤ 2 ^ (q + s) * K ^ (p - q) := by
      intro j hj P hP
      refine (hP _).trans ?_
      rw [one_div, inv_pow, div_inv_eq_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    by_cases hqs : s ≤ q
    · have hn : ((q : ℤ) - s) = ((q - s : ℕ) : ℤ) := by omega
      rw [hn, w546108, w247384]
      simp only [show ((q - s : ℕ) : ℤ) ≤ (p : ℤ) - s by omega, ↓reduceIte]
      have : (((p : ℤ) - s) - ((q - s : ℕ) : ℤ)).toNat = p - q := by omega
      rw [this]
      exact w462571 (q - s) (by omega) _ fun n => (w700477 (q - s) n).1
    · have hn : ((q : ℤ) - s) = -((s - q : ℕ) : ℤ) := by omega
      rw [hn, w520115, w247384]
      simp only [show -((s - q : ℕ) : ℤ) ≤ (p : ℤ) - s by omega, ↓reduceIte]
      have : (((p : ℤ) - s) - -((s - q : ℕ) : ℤ)).toNat = p - q := by omega
      rw [this]
      exact w462571 (s - q) (by omega) _ fun n => (w700477 (s - q) n).2
  rw [w094173]
  refine (Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans ?_
  refine (Finset.sum_le_sum fun q hq => ?_).trans ((w690634 s a p w994966).trans ?_)
  · have hq' : q ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hq)
    refine (map_mul_le_mul ν _ _).trans ?_
    have h1 : ν (z.coeff ((q : ℤ) - s)) ≤ 2 ^ (s * (q + 1)) := hz.2 q
    have h2 := w220495 q hq'
    calc ν (z.coeff ((q : ℤ) - s)) * ν ((Φ (single ((q : ℤ) - s) 1)).coeff ((p : ℤ) - s))
        ≤ 2 ^ (s * (q + 1)) * (2 ^ (q + s) * K ^ (p - q)) :=
          mul_le_mul h1 h2 (apply_nonneg _ _) (by positivity)
      _ = _ := by rw [w423438]; ring
  · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))

end w439130.w705092.w541206.v228379
