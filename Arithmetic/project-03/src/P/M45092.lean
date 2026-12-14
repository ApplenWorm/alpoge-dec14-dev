module
public import P.M13269

@[expose] public section

noncomputable section
namespace w439130.V.w121505

private theorem w018755 {n : ℕ} (h : 4 ≤ n) : 3 * n ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

private theorem w303352 (a L : ℕ) : One.w289288 (2 * a + 1) a (L + w353121 a 2) =
    8000 * (1000 * (a + 1)) ^ 3 * a * (L + (1000 * (a + 1)) ^ 2 + 1) := by
  unfold One.w289288 w353121; ring

private theorem w326805 (a L : ℕ) (ha : 0 < a) (hL : a ≤ L) :
    One.w289288 (2 * a + 1) a (L + w353121 a 2) + w353121 a 1 + 1 ≤ w353121 a 9 * L := by
  rw [w303352]
  simp only [w353121, pow_one]
  generalize hc : 1000 * (a + 1) = c
  have w009678 : 2000 ≤ c := by omega
  have hac : a ≤ c := by omega
  have w831488 : 1 ≤ L := by omega
  have hd : 4000000 ≤ c ^ 2 := by nlinarith
  have h1 : L + c ^ 2 + 1 ≤ 2 * c ^ 2 * L := by nlinarith [Nat.mul_le_mul hd w831488]
  have h2 : c + 1 ≤ c ^ 6 * L := by
    have h5 : 2 ≤ c ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) c)
    have w911673 : 2 * c ≤ c ^ 6 := by rw [pow_succ]; exact Nat.mul_le_mul_right c h5
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ w831488)
  have h3 : 16001 ≤ c ^ 3 := by nlinarith
  calc 8000 * c ^ 3 * a * (L + c ^ 2 + 1) + c + 1
      ≤ 8000 * c ^ 3 * c * (2 * c ^ 2 * L) + c ^ 6 * L := by rw [add_assoc]; gcongr
    _ = 16000 * (c ^ 6 * L) + c ^ 6 * L := by ring
    _ ≤ c ^ 3 * (c ^ 6 * L) := by nlinarith
    _ = c ^ 9 * L := by ring

private theorem w327723 {N c M : ℕ} (m : ℕ) (hc : 1 ≤ c) (hNM : N + 1 ≤ M)
    (hN : N + c + 1 ≤ 2 ^ N) :
    (2 * (m + 1) * size (N + c) + 2) ^ 2 ^ 2 ^ N ≤ (m + 2) ^ size M := by
  unfold size
  generalize hT : 2 ^ (N + c) = T
  have w944431 : 2 ≤ T := hT ▸ Nat.one_lt_two_pow (by omega)
  have hbase : 2 * (m + 1) * 2 ^ T + 2 ≤ (m + 2) ^ (T + 2) := by
    have h1 : 2 ^ T ≤ (m + 2) ^ T := Nat.pow_le_pow_left (by omega) T
    have h2 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
    have h3 : 2 * (m + 1) * 2 ^ T + 2 ≤ 2 ^ T * (m + 2) ^ 2 := by
      have e : 2 ^ T * (m + 2) ^ 2 = 2 * (m + 1) * 2 ^ T + 2 ^ T * (m * m + 2 * m + 2) := by ring
      rw [e]
      exact Nat.add_le_add_left (Nat.mul_le_mul h2 (Nat.le_add_left 2 _)) _
    rw [pow_add]
    exact h3.trans (Nat.mul_le_mul_right _ h1)
  have hT' : T + 2 ≤ 2 ^ 2 ^ N :=
    calc T + 2 ≤ 2 * T := by omega
      _ = 2 ^ (N + c + 1) := by rw [← hT, pow_succ, mul_comm]
      _ ≤ 2 ^ 2 ^ N := Nat.pow_le_pow_right two_pos hN
  have w354342 : (T + 2) * 2 ^ 2 ^ N ≤ 2 ^ 2 ^ M :=
    calc (T + 2) * 2 ^ 2 ^ N ≤ 2 ^ 2 ^ N * 2 ^ 2 ^ N := Nat.mul_le_mul_right _ hT'
      _ = 2 ^ 2 ^ (N + 1) := by rw [← pow_add, pow_succ, mul_two]
      _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hNM)
  calc (2 * (m + 1) * 2 ^ T + 2) ^ 2 ^ 2 ^ N ≤ ((m + 2) ^ (T + 2)) ^ 2 ^ 2 ^ N :=
        Nat.pow_le_pow_left hbase _
    _ = (m + 2) ^ ((T + 2) * 2 ^ 2 ^ N) := by rw [← pow_mul]
    _ ≤ (m + 2) ^ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by omega) w354342

private theorem w745406 {N c M : ℕ} (m a : ℕ) (hNM : N ≤ M) (ha : a + N + 4 ≤ 2 ^ N)
    (hN : N + c + 1 ≤ 2 ^ N) :
    2 * m * size (N + c) * (1 + a * 2 ^ (N + 2)) ≤ (m + 2) ^ size M := by
  unfold size
  have w690640 : 2 ^ N ≤ 2 ^ (N + c) := Nat.pow_le_pow_right two_pos (by omega)
  generalize hT : 2 ^ (N + c) = T at w690640
  have h1 : 1 + a * 2 ^ (N + 2) ≤ 2 ^ (a + N + 2) := by
    have w158765 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    have hp : 1 ≤ 2 ^ (N + 2) := Nat.one_le_two_pow
    calc 1 + a * 2 ^ (N + 2) ≤ (a + 1) * 2 ^ (N + 2) := by rw [add_mul, one_mul]; omega
      _ ≤ 2 ^ a * 2 ^ (N + 2) := Nat.mul_le_mul_right _ w158765
      _ = 2 ^ (a + N + 2) := by rw [← pow_add, add_assoc]
  have w354342 : T + a + N + 4 ≤ 2 ^ 2 ^ M :=
    calc T + a + N + 4 ≤ 2 * T := by omega
      _ = 2 ^ (N + c + 1) := by rw [← hT, pow_succ, mul_comm]
      _ ≤ 2 ^ 2 ^ N := Nat.pow_le_pow_right two_pos hN
      _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hNM)
  calc 2 * m * 2 ^ T * (1 + a * 2 ^ (N + 2)) ≤ 2 * m * 2 ^ T * 2 ^ (a + N + 2) := by gcongr
    _ = m * 2 ^ (T + a + N + 3) := by ring
    _ ≤ (m + 2) * (m + 2) ^ (T + a + N + 3) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    _ = (m + 2) ^ (T + a + N + 4) := by ring
    _ ≤ (m + 2) ^ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by omega) w354342

theorem w932296 : w493032 := by
  intro a L m X J ha hL hX w513829
  have hN1 := w326805 a L ha hL
  generalize hN : One.w289288 (2 * a + 1) a (L + w353121 a 2) = N at hN1 ⊢
  have hc1 : 1 ≤ w353121 a 1 := Nat.one_le_pow _ _ (by omega)
  have hcc : w353121 a 1 + a + 6 ≤ w353121 a 2 := by
    simp only [w353121, pow_one]
    generalize hc : 1000 * (a + 1) = c
    have w911673 : a + 6 ≤ c := by omega
    have w957186 : 2 * c ≤ c ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right c (by omega)
    omega
  have h2 : L + w353121 a 2 ≤ N := by
    rw [← hN]; unfold One.w289288
    have hK : 1 ≤ 10 ^ 12 * (2 * a + 1 + 1) ^ 3 * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have w619423 : 3 * N ≤ 2 ^ N := w018755 (by omega)
  have w463900 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  refine ⟨by omega, h2, (hL.trans Nat.lt_two_pow_self.le).trans
    (Nat.pow_le_pow_right two_pos (by omega)), ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ w463900) w513829
    exact_mod_cast w327723 m hc1 (by omega) (by omega)
  · have w117673 : 1 / 2 < Real.log X := by
      have w057751 : Real.log 2 ≤ Real.log X :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      linarith [Real.log_two_gt_d9]
    have hB : ((2 * m * size (N + w353121 a 1) * (1 + a * 2 ^ (N + 2)) : ℕ) : ℝ) ≤
        (((m + 2) ^ size (w353121 a 9 * L) : ℕ) : ℝ) := by
      exact_mod_cast w745406 m a (by omega) (by omega) (by omega)
    have w517688 := le_trans (mul_le_mul_of_nonneg_right hB w463900) w513829
    push_cast at w517688 ⊢
    have hs : (0 : ℝ) ≤ (size (N + w353121 a 1) : ℝ) := Nat.cast_nonneg _
    generalize (size (N + w353121 a 1) : ℝ) = s at w517688 hs ⊢
    rw [pow_succ (2 : ℝ) (N + 1)] at w517688
    have hP : (0 : ℝ) ≤ m * s * (a * 2 ^ (N + 1)) := by positivity
    nlinarith

end w439130.V.w121505
