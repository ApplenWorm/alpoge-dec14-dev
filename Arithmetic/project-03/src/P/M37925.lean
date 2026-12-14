import P.M16838
import P.M50379
import P.M84876

noncomputable section
namespace w439130.w611278.w960669.w077684
open Matrix Complex w595962
open scoped Nat

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {v : Fin g → ℝ}

namespace w204584

theorem w163237 (h : v354052 τ) (t : ℝ) (v x : Fin g → ℝ) :
    w463381 τ (fun i => v i + t * x i) =
      w463381 τ v + 2 * t * (∑ i, ∑ j, v i * ((τ i j).im * x j)) + t ^ 2 * w463381 τ x := by
  have hs : ∑ i, ∑ j, x i * ((τ i j).im * v j) = ∑ i, ∑ j, v i * ((τ i j).im * x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.symm.apply i j]; ring
  have e : 2 * t * (∑ i, ∑ j, v i * ((τ i j).im * x j)) =
      t * (∑ i, ∑ j, v i * ((τ i j).im * x j)) + t * ∑ i, ∑ j, x i * ((τ i j).im * v j) := by
    rw [hs]; ring
  rw [e]
  simp only [w463381, dotProduct, mulVec, map_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem w285663 (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  have h : |m| ≤ m ^ 2 := by
    rw [← sq_abs]; exact Int.le_self_sq _
  exact_mod_cast h

theorem w186432 (h : v354052 τ) {r : ℝ} (w573381 : ∀ i, |v i| ≤ r) (n : Fin g → ℤ) :
    |∑ i, ∑ j, v i * ((τ i j).im * (n j : ℝ))| ≤ g ^ 2 * r * ∑ j, (τ j j).im * (n j : ℝ) ^ 2 := by
  calc _ ≤ ∑ i, ∑ j, |v i * ((τ i j).im * (n j : ℝ))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin g, ∑ j, r * (g * (τ j j).im * (n j : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : |(τ i j).im| ≤ g * (τ j j).im := h.hermite.size i j
        rw [abs_mul, abs_mul]
        exact mul_le_mul (w573381 i) (mul_le_mul h1 (w285663 _) (abs_nonneg _) ((abs_nonneg _).trans h1))
          (by positivity) ((abs_nonneg _).trans (w573381 i))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

theorem w952080 (h : v354052 τ) {M : ℝ} (hM : 4 * g ^ 2 * (g + 1)! ≤ M) (w573381 : ∀ i, |v i| ≤ 1)
    (k : Fin g → ℤ) :
    w463381 τ v + M ^ 2 / (4 * (g + 1)!) * ∑ i, |(k i : ℝ)| ≤ w463381 τ fun i => v i + M * k i := by
  have hK : (0 : ℝ) < (g + 1)! := by exact_mod_cast Nat.factorial_pos (g + 1)
  have w646646 : 0 ≤ M := le_trans (by positivity) hM
  have hc := (abs_le.1 (w186432 h w573381 k)).1
  have hf : ∑ j, (τ j j).im * (k j : ℝ) ^ 2 ≤ (g + 1)! * w463381 τ fun i => k i := h.hermite.form fun i => k i
  have hS : ∑ i, |(k i : ℝ)| ≤ 2 * ∑ j, (τ j j).im * (k j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (w285663 _).trans ?_
    nlinarith [h.w524889 j, sq_nonneg (k j : ℝ)]
  have hS0 : 0 ≤ ∑ i, |(k i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [w163237 h M v fun i => k i]
  generalize ∑ i, |(k i : ℝ)| = S at *
  generalize ∑ j, (τ j j).im * (k j : ℝ) ^ 2 = D at *
  generalize ∑ i, ∑ j, v i * ((τ i j).im * (k j : ℝ)) = C at *
  generalize (w463381 τ fun i => k i) = Q at *
  generalize ((g + 1)! : ℝ) = K at *
  have hD : 0 ≤ D := by linarith
  have h1 : -(2 * M * g ^ 2 * D) ≤ 2 * M * C := by nlinarith
  have h2 : M ^ 2 * D ≤ K * (M ^ 2 * Q) := by nlinarith [sq_nonneg M]
  have h3 : 2 * M * g ^ 2 * D * K ≤ M * (M / 2) * D := by
    have := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ M * D / 2)
    nlinarith
  have key : M ^ 2 * S / 4 ≤ K * (2 * M * C + M ^ 2 * Q) := by nlinarith [mul_le_mul_of_nonneg_left h1 hK.le]
  have : M ^ 2 / (4 * K) * S ≤ 2 * M * C + M ^ 2 * Q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith


theorem w887439 {y a : ℝ} (hy : 0 ≤ y) (ha : 1 ≤ a) (d : ℕ) :
    (1 + y) ^ d ≤ a ^ d * Real.exp (d * y / a) := by
  have ha0 : 0 < a := by linarith
  have h1 : 1 + y ≤ a * Real.exp (y / a) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y / a)) ha0.le
    have e : a * (y / a + 1) = y + a := by field_simp
    linarith
  calc (1 + y) ^ d ≤ (a * Real.exp (y / a)) ^ d := pow_le_pow_left₀ (by linarith) h1 d
    _ = a ^ d * Real.exp (d * y / a) := by rw [mul_pow, ← Real.exp_nat_mul, mul_div_assoc]

theorem w310097 (u : Fin g → ℝ) : ‖w745677 τ 0 u‖ = Real.exp (-(Real.pi * w463381 τ u)) := by
  rw [w632444]
  congr 1
  simp [w463381, dotProduct]

theorem w037258 {n : Fin g → ℤ} (hn : n ≠ 0) : 1 ≤ ∑ i, |(n i : ℝ)| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  have e : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  exact e.trans (Finset.single_le_sum (f := fun i => |(n i : ℝ)|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

theorem w493747 {M : ℝ} (hM : 0 ≤ M) (w573381 : ∀ i, |v i| ≤ 1) (k : Fin g → ℤ) :
    ∑ i, |v i + M * k i| ≤ g + M * ∑ i, |(k i : ℝ)| := by
  calc ∑ i, |v i + M * k i| ≤ ∑ i, (1 + M * |(k i : ℝ)|) :=
        Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans (add_le_add (w573381 i) (by rw [abs_mul, abs_of_nonneg hM]))
    _ = g + M * ∑ i, |(k i : ℝ)| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Finset.mul_sum]

end w204584

namespace w204584

theorem w508577 {g d M : ℕ} (hM : w060991 g d ≤ M) :
    4 * (g : ℝ) ^ 2 * (g + 1)! ≤ M ∧ ((d : ℝ) + 4 * g + 2) * (4 * (g + 1)!) ≤ M ∧
      8 * ((d : ℝ) + 1) * (g + 1)! ≤ M ∧ (1 : ℝ) ≤ M := by
  have hK : (1 : ℝ) ≤ (g + 1)! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP : 4 * (4 * (g + d) + 15) ≤ 2 ^ (4 * (g + d + 4)) := by
    have h1 := Nat.lt_two_pow_self (n := 4 * (g + d) + 14)
    have h2 : 2 ^ (4 * (g + d + 4)) = 4 * 2 ^ (4 * (g + d) + 14) := by
      rw [show 4 * (g + d + 4) = 2 + (4 * (g + d) + 14) by ring, pow_add]
      norm_num
    rw [h2]
    linarith
  have hQ : 4 * g ^ 2 ≤ 2 ^ (4 * (g + d + 4)) := by
    have h1 : g ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 2
    have h3 : 2 ^ (g * 2 + 2) ≤ 2 ^ (4 * (g + d + 4)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← pow_mul] at h1
    rw [pow_add] at h3
    linarith
  have w378092 : (2 : ℝ) ^ (4 * (g + d + 4)) * (g + 1)! ≤ M := by
    have := hM
    unfold w060991 at this
    exact_mod_cast this
  have hA : (4 * (4 * ((g : ℝ) + d) + 15)) * (g + 1)! ≤ M :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hP) (by positivity)) w378092
  have hga : 4 * (g : ℝ) ^ 2 * (g + 1)! ≤ M :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (by positivity)) w378092
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w114801 : 0 ≤ (g : ℝ) * (g + 1)! := mul_nonneg hg0 (by positivity)
  have w112528 : 0 ≤ (d : ℝ) * (g + 1)! := mul_nonneg w579870 (by positivity)
  refine ⟨hga, by linarith, by linarith, by linarith⟩

theorem w787492 {g d M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {F : (Fin g → ℝ) → (Fin g → ℝ) → ℂ} {B : ℝ}
    {v v' : Fin g → ℝ} (hτ : v354052 τ) (hM : w060991 g d ≤ M) (w573381 : ∀ j, |v j| ≤ 1) (hv' : ∀ j, |v' j| ≤ 1)
    (hF : ∀ x x', ‖F x x'‖ ≤ B * (1 + M * (∑ j, |x j| + ∑ j, |x' j|)) ^ d) (hB : 0 ≤ B)
    (k : (Fin g → ℤ) × (Fin g → ℤ)) : ‖w059773 M τ F v v' k‖ ≤
      B * (8 * (d + 1) * (g + 1)!) ^ d * Real.exp M * ‖w745677 τ 0 v * w745677 τ 0 v'‖ *
        Real.exp (-(2 * ((M : ℝ) ^ 2 / (4 * (g + 1)!)) * (∑ i, |(k.1 i : ℝ)| + ∑ i, |(k.2 i : ℝ)|))) := by
  obtain ⟨hga, -, haM, hM1⟩ := w508577 hM
  have hK : (0 : ℝ) < (g + 1)! := by exact_mod_cast Nat.factorial_pos (g + 1)
  have hK1 : (1 : ℝ) ≤ (g + 1)! := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have w333139 : (g : ℝ) ≤ (g + 1)! := by exact_mod_cast (Nat.le_succ g).trans (Nat.self_le_factorial (g + 1))
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w646646 : (0 : ℝ) ≤ M := by linarith
  have hx := w493747 w646646 w573381 k.1
  have hx' := w493747 w646646 hv' k.2
  have hg1 := w952080 hτ hga w573381 k.1
  have hg2 := w952080 hτ hga hv' k.2
  have w644548 := hF (fun i => v i + M * k.1 i) (fun i => v' i + M * k.2 i)
  have hS1 : 0 ≤ ∑ i, |(k.1 i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hS2 : 0 ≤ ∑ i, |(k.2 i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [w059773, norm_mul, norm_mul, w310097, w310097, norm_mul,
    w310097, w310097]
  generalize ∑ i, |(k.1 i : ℝ)| = S1 at *
  generalize ∑ i, |(k.2 i : ℝ)| = w649985 at *
  generalize ((g + 1)! : ℝ) = K at *
  generalize hL : (M : ℝ) ^ 2 / (4 * K) = L at *
  have hLK : L * (4 * K) = (M : ℝ) ^ 2 := by rw [← hL]; field_simp
  have w262360 : 0 ≤ L := by rw [← hL]; positivity
  generalize hY : (M : ℝ) * (∑ j, |v j + M * k.1 j| + ∑ j, |v' j + M * k.2 j|) = Y at w644548
  have w597482 : 0 ≤ Y := by
    rw [← hY]
    exact mul_nonneg w646646 (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have w651264 : Y ≤ M * (2 * g + M * (S1 + w649985)) := by
    rw [← hY]
    exact mul_le_mul_of_nonneg_left (by linarith) w646646
  have w350689 : 1 ≤ 8 * ((d : ℝ) + 1) * K := by nlinarith
  have w462571 := w887439 w597482 w350689 d
  have w354342 : d * Y / (8 * ((d : ℝ) + 1) * K) ≤ M + L * (S1 + w649985) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have e : (M + L * (S1 + w649985) / 2) * (8 * ((d : ℝ) + 1) * K) =
        8 * (d + 1) * K * M + (d + 1) * (S1 + w649985) * (L * (4 * K)) := by ring
    rw [e, hLK]
    have t0 := mul_le_mul_of_nonneg_right w333139 w579870
    have t1 : (g : ℝ) * d ≤ 4 * (d + 1) * K := by linarith
    have t2 := mul_le_mul_of_nonneg_right t1 w646646
    have w823203 := mul_le_mul_of_nonneg_left w651264 w579870
    have w748634 := mul_nonneg (sq_nonneg (M : ℝ)) (add_nonneg hS1 hS2)
    linarith
  have hFa : ‖F (fun i => v i + M * k.1 i) (fun i => v' i + M * k.2 i)‖ ≤
      B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp (d * Y / (8 * ((d : ℝ) + 1) * K)) := by
    rw [mul_assoc]
    exact w644548.trans (mul_le_mul_of_nonneg_left w462571 hB)
  have key : d * Y / (8 * ((d : ℝ) + 1) * K) + -(Real.pi * w463381 τ fun i => v i + M * k.1 i) +
      -(Real.pi * w463381 τ fun i => v' i + M * k.2 i) ≤
      M + -(Real.pi * w463381 τ v) + -(Real.pi * w463381 τ v') + -(2 * L * (S1 + w649985)) := by
    have w147088 : 0 ≤ L * (S1 + w649985) := mul_nonneg w262360 (add_nonneg hS1 hS2)
    have f1 := mul_le_mul_of_nonneg_left hg1 Real.pi_pos.le
    have f2 := mul_le_mul_of_nonneg_left hg2 Real.pi_pos.le
    have w207706 := mul_nonneg (by linarith [Real.pi_gt_three] : (0 : ℝ) ≤ Real.pi - 3) w147088
    linarith
  have w674354 : 0 ≤ B * (8 * ((d : ℝ) + 1) * K) ^ d := mul_nonneg hB (by positivity)
  calc _ ≤ B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp (d * Y / (8 * ((d : ℝ) + 1) * K)) *
        Real.exp (-(Real.pi * w463381 τ fun i => v i + M * k.1 i)) *
        Real.exp (-(Real.pi * w463381 τ fun i => v' i + M * k.2 i)) := by gcongr
    _ = B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp (d * Y / (8 * ((d : ℝ) + 1) * K) +
        -(Real.pi * w463381 τ fun i => v i + M * k.1 i) + -(Real.pi * w463381 τ fun i => v' i + M * k.2 i)) := by
        rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ B * (8 * ((d : ℝ) + 1) * K) ^ d *
        Real.exp (M + -(Real.pi * w463381 τ v) + -(Real.pi * w463381 τ v') + -(2 * L * (S1 + w649985))) := by
        gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring

end w204584

open w204584 in
theorem w630781 : w204584 := by
  intro g d M τ F B v v' hτ hM w573381 hv' hF
  obtain ⟨-, hA, haM, hM1⟩ := w508577 hM
  have hK : (0 : ℝ) < (g + 1)! := by exact_mod_cast Nat.factorial_pos (g + 1)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hB : 0 ≤ B := by
    have h := hF 0 0
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, add_zero, mul_zero, one_pow, mul_one] at h
    exact (norm_nonneg _).trans h
  have w220495 := w787492 hτ hM w573381 hv' hF hB
  have hθ : 0 ≤ ‖w745677 τ 0 v * w745677 τ 0 v'‖ := norm_nonneg _
  generalize ((g + 1)! : ℝ) = K at *
  generalize hL : (M : ℝ) ^ 2 / (4 * K) = L at w220495
  generalize ‖w745677 τ 0 v * w745677 τ 0 v'‖ = θ at *
  have w836084 : ((d : ℝ) + 4 * g + 2) * M ≤ L := by
    rw [← hL, le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_right hA (by linarith : (0 : ℝ) ≤ M)
    rw [sq]
    linarith
  have w831488 : 1 ≤ L := by nlinarith
  set C := B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp M * θ with hC
  have w819175 : 0 ≤ C := by positivity
  have hs := w631403 (0 : Fin g → ℝ)
  simp only [Pi.zero_apply, zero_add, Fintype.card_fin] at hs
  have hw := Summable.mul_of_nonneg hs.1 hs.1 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have w317757 : ∑' k : (Fin g → ℤ) × (Fin g → ℤ), Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|) ≤
      4 ^ g * 4 ^ g := by
    rw [← hs.1.tsum_mul_tsum hs.1 hw]
    exact mul_le_mul hs.2 hs.2 (tsum_nonneg fun _ => (Real.exp_pos _).le) (by positivity)
  have w354342 : ∀ k : (Fin g → ℤ) × (Fin g → ℤ), Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|) =
      Real.exp (-(∑ i, |(k.1 i : ℝ)| + ∑ i, |(k.2 i : ℝ)|)) := fun k => by rw [← Real.exp_add]; ring_nf
  have w301880 : ∀ k, ‖w059773 M τ F v v' k‖ ≤
      C * (Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|)) := fun k => by
    refine (w220495 k).trans ?_
    rw [w354342]
    have hS : 0 ≤ ∑ i, |(k.1 i : ℝ)| + ∑ i, |(k.2 i : ℝ)| :=
      add_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    gcongr
    nlinarith
  refine ⟨Summable.of_norm_bounded (hw.mul_left C) w301880, ?_⟩
  have htail : ∀ k : (Fin g → ℤ) × (Fin g → ℤ), ‖if k = 0 then 0 else w059773 M τ F v v' k‖ ≤
      C * Real.exp (-L) * (Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|)) := fun k => by
    split_ifs with hk
    · rw [norm_zero]; positivity
    · refine (w220495 k).trans ?_
      rw [w354342, mul_assoc C, ← Real.exp_add]
      have hS1 : 0 ≤ ∑ i, |(k.1 i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hS2 : 0 ≤ ∑ i, |(k.2 i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hS : 1 ≤ ∑ i, |(k.1 i : ℝ)| + ∑ i, |(k.2 i : ℝ)| := by
        by_cases h1 : k.1 = 0
        · have h2 : k.2 ≠ 0 := fun h2 => hk (Prod.ext h1 h2)
          linarith [w037258 h2]
        · linarith [w037258 h1]
      gcongr
      nlinarith
  refine (tsum_of_norm_bounded ((hw.mul_left (C * Real.exp (-L))).hasSum) htail).trans ?_
  rw [tsum_mul_left]
  have e1 : (8 * ((d : ℝ) + 1) * K) ^ d ≤ Real.exp (d * M) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (haM.trans (by linarith [Real.add_one_le_exp (M : ℝ)])) d
  have w033666 : (4 : ℝ) ≤ Real.exp 2 := by
    have h := Real.add_one_le_exp 1
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have e2 : (4 : ℝ) ^ g * 4 ^ g ≤ Real.exp (4 * g) := by
    have h : (4 : ℝ) ^ g ≤ Real.exp (g * 2) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) w033666 g
    calc (4 : ℝ) ^ g * 4 ^ g ≤ Real.exp (g * 2) * Real.exp (g * 2) := mul_le_mul h h (by positivity) (by positivity)
      _ = Real.exp (4 * g) := by rw [← Real.exp_add]; ring_nf
  have w694113 : Real.exp (d * M) * Real.exp M * Real.exp (-L) * Real.exp (4 * g) ≤ Real.exp (-M) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith
  calc C * Real.exp (-L) * ∑' k : (Fin g → ℤ) × (Fin g → ℤ),
        Real.exp (-∑ i, |(k.1 i : ℝ)|) * Real.exp (-∑ i, |(k.2 i : ℝ)|)
      ≤ C * Real.exp (-L) * (4 ^ g * 4 ^ g) := by gcongr
    _ ≤ B * θ * (Real.exp (d * M) * Real.exp M * Real.exp (-L) * Real.exp (4 * g)) := by
        rw [hC]
        have w793849 : 0 ≤ B * θ := mul_nonneg hB hθ
        have := mul_le_mul e1 e2 (by positivity) (by positivity)
        calc B * (8 * ((d : ℝ) + 1) * K) ^ d * Real.exp M * θ * Real.exp (-L) * (4 ^ g * 4 ^ g)
            = B * θ * (Real.exp M * Real.exp (-L)) * ((8 * ((d : ℝ) + 1) * K) ^ d * (4 ^ g * 4 ^ g)) := by ring
          _ ≤ B * θ * (Real.exp M * Real.exp (-L)) * (Real.exp (d * M) * Real.exp (4 * g)) := by gcongr
          _ = _ := by ring
    _ ≤ B * θ * Real.exp (-M) := by gcongr
    _ = B * Real.exp (-M) * θ := by ring

end w439130.w611278.w960669.w077684
