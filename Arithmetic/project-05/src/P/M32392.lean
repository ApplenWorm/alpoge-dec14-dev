module
public import P.M93280
public import P.M80387

@[expose] public section

noncomputable section

namespace w439130.w409989.w451509

open w351061 w387988 w439130.w409989 w439130.w409989.w257073

namespace w828517

theorem w908580 (w548096 : w771197) (δ K : ℝ) (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : w481361 δ K)
    (x a b c d : ℕ) (hn1 : 1 ≤ a ^ 2 * b ^ 3) (hnx : a ^ 2 * b ^ 3 ≤ x)
    (hcd : a ^ 2 * b ^ 3 + 1 = c ^ 2 * d ^ 3) (hb : b ≠ 0) (hd : d ≠ 0) :
    ((b * d : ℕ) : ℝ) ≤ (K * ((2 : ℝ) * x) ^ δ) ^ 2 := by
  have hab := w548096 δ K hδ hK (a ^ 2 * b ^ 3) a b c d (by omega) rfl hcd
  have hn2 : ((a ^ 2 * b ^ 3 + 1 : ℕ) : ℝ) ≤ 2 * x := by
    have : a ^ 2 * b ^ 3 + 1 ≤ 2 * x := by omega
    exact_mod_cast this
  have w676610 : (1 : ℝ) ≤ ((b * d : ℕ) : ℝ) := by
    have : 1 ≤ b * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hb hd)
    exact_mod_cast this
  have hB : ((b * d : ℕ) : ℝ) ^ ((1 + δ) / 2) ≤ K * ((2 : ℝ) * x) ^ δ :=
    hab.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hn2 hδ.le) hK0)
  exact w515667 δ _ _ hδ.le w676610 hB

theorem w450571 (w641307 : w752572) (hP : w168232) (w548096 : w771197)
    (δ K : ℝ) (hδ : 0 < δ) (hK0 : 0 ≤ K) (hK : w481361 δ K) (x : ℕ) (hx : 1 ≤ x) :
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ w958142 n ∧ w958142 (n + 1)}.ncard : ℝ) ≤
      K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
  set M : ℝ := (K * ((2 : ℝ) * x) ^ δ) ^ 2 with hM
  have w646646 : 0 ≤ M := sq_nonneg _
  set N : ℕ := ⌊M⌋₊
  have hNM : (N : ℝ) ≤ M := Nat.floor_le w646646
  have w725415 := w091244 hP x N
    {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ w958142 n ∧ w958142 (n + 1)} (by
      rintro n ⟨hn1, hnx, hpn, w778847⟩
      obtain ⟨a, b, rfl⟩ := w641307 _ hpn
      obtain ⟨c, d, hcd⟩ := w641307 _ w778847
      have ha : a ≠ 0 := by rintro rfl; simp at hn1
      have hb : b ≠ 0 := by rintro rfl; simp at hn1
      have hd : d ≠ 0 := by rintro rfl; simp at hcd
      have w550195 := w908580 w548096 δ K hδ hK0 hK x a b c d hn1 hnx hcd hb hd
      have w369194 : b ≤ N := by
        apply Nat.le_floor
        have : b ≤ b * d := Nat.le_mul_of_pos_right b (Nat.pos_of_ne_zero hd)
        exact (Nat.cast_le.mpr this).trans w550195
      have w490760 : d ≤ N := by
        apply Nat.le_floor
        have : d ≤ b * d := Nat.le_mul_of_pos_left d (Nat.pos_of_ne_zero hb)
        exact (Nat.cast_le.mpr this).trans w550195
      have hax : a ≤ x := by
        have h1 : a ≤ a ^ 2 := by nlinarith [Nat.pos_of_ne_zero ha]
        have h2 : a ^ 2 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      exact ⟨a, b, c, d, rfl, by rw [mul_comm (d ^ 3), ← hcd]; ring, Nat.pos_of_ne_zero ha, hax,
        Nat.pos_of_ne_zero hb, w369194, Nat.pos_of_ne_zero hd, w490760⟩)
  have w979154 : (({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ w958142 n ∧ w958142 (n + 1)}.ncard : ℕ) : ℝ) ≤
      (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := by exact_mod_cast w725415
  have w463900 := w381418 δ hδ x hx
  have w775561 : M = K ^ 2 * (2 ^ δ) ^ 2 * ((x : ℝ) ^ δ) ^ 2 := by
    rw [hM, Real.mul_rpow (by norm_num) (by positivity)]
    ring
  have w595136 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have w262360 : (0 : ℝ) ≤ (Nat.log 2 x : ℕ) + 1 := by positivity
  calc _ ≤ (N : ℝ) * N * ((Nat.log 2 x : ℕ) + 1) := w979154
    _ ≤ M * M * ((1 / (δ * Real.log 2) + 1) * (x : ℝ) ^ δ) := by
      apply mul_le_mul (mul_le_mul hNM hNM w595136 w646646) w463900 w262360 (mul_nonneg w646646 w646646)
    _ = K ^ 4 * (2 ^ δ) ^ 4 * (1 / (δ * Real.log 2) + 1) * ((x : ℝ) ^ δ) ^ 5 := by
      rw [w775561]; ring

theorem v159485 (j : ℕ) (K : ℝ) :
    K ^ 4 * (2 ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 *
        (1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1) ≤
      16 * K ^ 4 * (10 * j + 11) := by
  have hδ1 : 1 / (5 * ((j : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have h2 : (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
      _ = 2 := Real.rpow_one 2
  have w739633 : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1))) := by positivity
  have w777271 : ((2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 ≤ 16 := by
    calc ((2 : ℝ) ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ w739633 h2 4
      _ = 16 := by norm_num
  have w667311 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hinv : 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1 ≤ 10 * j + 11 := by
    have w308160 : 0 < Real.log 2 := by linarith
    have heq : 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) = 5 * ((j : ℝ) + 1) / Real.log 2 := by
      field_simp
    have : 5 * ((j : ℝ) + 1) / Real.log 2 ≤ 10 * ((j : ℝ) + 1) := by
      rw [div_le_iff₀ w308160]
      nlinarith
    rw [heq]
    linarith
  have w156710 : 0 ≤ K ^ 4 := by positivity
  have hI0 : 0 ≤ 1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1 := by
    have : 0 < Real.log 2 := by linarith
    positivity
  calc K ^ 4 * (2 ^ (1 / (5 * ((j : ℝ) + 1)))) ^ 4 *
        (1 / (1 / (5 * ((j : ℝ) + 1)) * Real.log 2) + 1)
      ≤ K ^ 4 * 16 * (10 * j + 11) :=
        mul_le_mul (mul_le_mul_of_nonneg_left w777271 w156710) hinv hI0 (by positivity)
    _ = 16 * K ^ 4 * (10 * j + 11) := by ring

end w828517

open w828517 in
theorem w855963 : w828517 := by
  intro w641307 hP w548096 j K x hK hx
  set δ : ℝ := 1 / (5 * ((j : ℝ) + 1)) with w930953
  have hδ : 0 < δ := by positivity
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hc := w450571 w641307 hP w548096 δ K hδ hK0 hK x hx
  have w238005 : ((x : ℝ) ^ δ) ^ 5 = (x : ℝ) ^ (1 / ((j : ℝ) + 1)) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    rw [w930953]
    field_simp
    push_cast
    ring
  have hxe : (0 : ℝ) ≤ (x : ℝ) ^ (1 / ((j : ℝ) + 1)) := by positivity
  rw [w238005] at hc
  refine hc.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_right (v159485 j K) hxe

end w439130.w409989.w451509
