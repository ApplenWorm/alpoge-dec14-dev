module

public import P.M48366
public import P.M08298
public import P.M84415

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

private theorem w202877 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    w081091 n (c • a) b = c * w081091 n a b := by
  unfold w081091
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem w930995 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    w081091 n a (c • b) = c * w081091 n a b := by
  unfold w081091
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem w276882 (c : ℝ≥0) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : w841544 sc)
    (w008289 : w.w514595 sc Q a) (w453307 : w.w514595 sc Q (c • a))
    (w019837 : w.w514595 sc Q ((1 / 2 : ℝ≥0) • (a + c • a))) {w872185 : w551197 w sc q ((1 / 2 : ℝ≥0) • (a + c • a))}
    (w124710 : w464626 w872185) {w821149 : w551197 w sc q a} {w445847 : w551197 w sc q (c • a)}
    (ha : w464626 w821149) (hca : w464626 w445847) : w623087 (w889322.smul c w821149.tow889322) w445847.tow889322 ((1 + c) * v670591 sc 2) := by
  intro X hX
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : 0 < sc.T := by linarith
  have hc : (0 : ℝ) ≤ c := c.2
  obtain ⟨u, w428303⟩ : ∃ u : ℝ, u = sc.T ^ (-(1 / 9 : ℝ)) := ⟨_, rfl⟩
  have hu0 : 0 < u := w428303 ▸ Real.rpow_pos_of_pos w404670 _
  have hu1 : u ≤ 1 := w428303 ▸ Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have w462571 : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 9 : ℝ) * k) := fun k => by
    rw [w428303, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
  have w746734 : 1 / sc.T = u ^ 9 := by
    rw [w462571]
    norm_num [Real.rpow_neg_one]
  have he1 : v670591 sc 1 = u ^ 3 := by
    rw [w462571, v670591]
    norm_num
  have w441559 : v670591 sc 2 = u := by
    rw [w428303, v670591]
    norm_num
  have w348526 : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have w254026 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hna := abs_le.mp (ha.w803044 X hX)
  have hnca := abs_le.mp (hca.w803044 X hX)
  have hip := abs_le.mp (w703840 hQ w869645 hT w008289 w453307 w019837 w124710 ha hca hX)
  rw [w202877, w930995] at hnca
  rw [w930995] at hip
  rw [w746734] at hna hnca
  rw [w441559] at hip
  set g := w081091 sc.n a a
  set A := w225675 (w821149.Y X)
  set B := w225675 (w445847.Y X)
  set P := w530770 (w821149.Y X) (w445847.Y X)
  have hd : dist ((w889322.smul c w821149.tow889322).Y X) (w445847.tow889322.Y X) ^ 2 = (c : ℝ) ^ 2 * A ^ 2 + B ^ 2 - 2 * c * P := by
    show dist (c • w821149.Y X) (w445847.Y X) ^ 2 = _
    rw [v758105, w889675, w126598]
    ring
  have h1 : (c : ℝ) ^ 2 * A ^ 2 ≤ (c : ℝ) ^ 2 * (g + u ^ 9) :=
    mul_le_mul_of_nonneg_left (by linarith [hna.2]) (sq_nonneg _)
  have h3 : 2 * c * ((c : ℝ) * g - u ^ 2 / 100) ≤ 2 * c * P :=
    mul_le_mul_of_nonneg_left (by linarith [hip.1]) (by positivity)
  have hsq : dist ((w889322.smul c w821149.tow889322).Y X) (w445847.tow889322.Y X) ^ 2 ≤ ((1 + c) * v670591 sc 2) ^ 2 := by
    rw [hd, w441559]
    have w456038 : ((c : ℝ) ^ 2 + 1) * u ^ 9 ≤ ((c : ℝ) ^ 2 + 1) * u ^ 2 :=
      mul_le_mul_of_nonneg_left w348526 (by positivity)
    have w475049 : (c : ℝ) * (u ^ 2 / 100) ≤ (c : ℝ) * u ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u]) hc
    nlinarith [hnca.2]
  have hK : 0 ≤ (1 + (c : ℝ)) * v670591 sc 2 := by rw [w441559]; positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hK two_ne_zero).mp hsq

end w920300.w648824
