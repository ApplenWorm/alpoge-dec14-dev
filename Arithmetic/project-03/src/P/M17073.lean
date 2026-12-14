import P.M91223

noncomputable section
namespace w439130.V.w121505.w416015.w139989
open w439130.V.w121505

private lemma w646799 (h : w967228) (a β : ℕ) :
    a ≤ w442725 a β ∧ 2 ^ (β + 1) ≤ w442725 a β ∧ 1 ≤ w442725 a β := by
  have hR : w252182 a β ≤ w442725 a β := by
    have h1 : w252182 a β ≤ w314825 0 (w252182 a β) :=
      (h.1 0 0 (w252182 a β) (w252182 a β) le_rfl le_rfl).2.2.1
    exact h1.trans (Nat.le_self_pow (by norm_num) _)
  have hk : ∀ k, k ≤ (a + 11) ^ 163 * (β + 1) → 2 ^ k ≤ w442725 a β := by
    intro k hk
    refine le_trans (b := w252182 a β) ?_ hR
    rw [w252182]
    exact Nat.pow_le_pow_right (by norm_num) hk
  have hpos : 0 < (a + 11) ^ 163 := pow_pos (by omega) 163
  refine ⟨?_, ?_, ?_⟩
  · refine (Nat.lt_two_pow_self).le.trans (hk a ?_)
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  · exact hk _ (Nat.le_mul_of_pos_left _ hpos)
  · exact (Nat.one_le_two_pow).trans (hk 0 (Nat.zero_le _))

private lemma w880314 (h : w967228) (a β L d : ℕ) (hd : d ≤ a) :
    4 * w442725 a β ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 ≤
      size (L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 6) := by
  obtain ⟨ha, hb, h1⟩ := w646799 h a β
  set A := w442725 a β
  set L' := L + w353121 A 1 + w353121 A 6
  have hb' : 2 ^ (β + 3) ≤ 4 * A := by
    rw [show β + 3 = β + 1 + 2 by omega, pow_add]; omega
  calc 4 * A ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 ≤ 4 * A ^ 2 * (3 * A) * (4 * A) * A ^ 2 := by
        gcongr; omega
    _ ≤ (1000 * (A + 1)) ^ 6 := by
        have : A ≤ 1000 * (A + 1) := by omega
        calc 4 * A ^ 2 * (3 * A) * (4 * A) * A ^ 2 = 48 * A ^ 6 := by ring
          _ ≤ 1000 * (A + 1) ^ 6 := by gcongr <;> omega
          _ ≤ (1000 * (A + 1)) ^ 6 := by rw [mul_pow]; gcongr; norm_num
    _ ≤ L' := by simp only [L', w353121]; omega
    _ ≤ 2 ^ L' := (Nat.lt_two_pow_self).le
    _ ≤ size L' := Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le

private lemma w249879 (h : w967228) (a β L : ℕ) (hL : w442725 a β ≤ L) :
    L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 6 + 1 ≤ depth a β * L := by
  obtain ⟨-, -, h1⟩ := w646799 h a β
  set A := w442725 a β
  have hm : 1 ≤ v490912 (a ^ 2 + 1) A := (h.1 (a ^ 2 + 1) (a ^ 2 + 1) A A le_rfl le_rfl).2.2.2.2.1
  have hc : 2 ≤ 1000 * (A + 1) := by omega
  have w831488 : 1 ≤ L := h1.trans hL
  set c := 1000 * (A + 1)
  have w578199 : c ^ 9 ≤ depth a β := by
    simp only [depth, w353121]; exact Nat.le_mul_of_pos_right _ hm
  have w911673 : c + c ^ 6 + 1 ≤ c ^ 9 - 1 := by
    have e1 : c ≤ c ^ 6 := Nat.le_self_pow (by norm_num) c
    have e2 : 4 * c ^ 6 ≤ c ^ 9 := by
      calc 4 * c ^ 6 ≤ c ^ 3 * c ^ 6 := by
            gcongr; calc 4 ≤ 2 ^ 3 := by norm_num
              _ ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
        _ = c ^ 9 := by ring
    have w694113 : 1 ≤ c ^ 6 := Nat.one_le_pow _ _ (by omega)
    omega
  calc L + w353121 A 1 + w353121 A 6 + 1 = L + (c + c ^ 6 + 1) := by simp only [w353121, c, pow_one]; ring
    _ ≤ L + (c ^ 9 - 1) * L := by
        have := Nat.le_mul_of_pos_right (c ^ 9 - 1) w831488; omega
    _ = c ^ 9 * L := by
        have : 1 ≤ c ^ 9 := Nat.one_le_pow _ _ (by omega)
        zify [this]; ring
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ w578199

private lemma w205574 (h : w967228) (a β L m d : ℕ) (hd : d ≤ a) (hL : w442725 a β ≤ L) :
    4 * w442725 a β ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 *
        size (L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 6) ≤
      (m + 2) ^ size (depth a β * L) := by
  set L' := L + w353121 (w442725 a β) 1 + w353121 (w442725 a β) 6
  set D := depth a β * L
  have hD : L' + 1 ≤ D := w249879 h a β L hL
  calc _ ≤ size L' * size L' := Nat.mul_le_mul_right _ (w880314 h a β L d hd)
    _ = size (L' + 1) := by simp only [size, pow_succ, pow_mul]; ring
    _ ≤ size D := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hD)
    _ ≤ 2 ^ size D := (Nat.lt_two_pow_self).le
    _ ≤ (m + 2) ^ size D := Nat.pow_le_pow_left (by omega) _

theorem w401205 : w819753 := by
  intro h a β X L m d J ha hd hX hL w513829
  dsimp only
  have w083233 := w205574 h a β L m d hd hL
  obtain ⟨-, -, hA⟩ := w646799 h a β
  generalize depth a β * L = D at w513829 w083233
  generalize w442725 a β = A at hA w083233 ⊢
  generalize L + w353121 A 1 + w353121 A 6 = K at w083233 ⊢
  have w246520 : 0.6931471803 < Real.log X :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hM : Real.log ((X ^ size K : ℕ) : ℝ) = (size K : ℝ) * Real.log X := by
    push_cast; exact Real.log_pow _ _
  generalize Real.log ((X ^ size K : ℕ) : ℝ) = w234606 at hM ⊢
  have hsize : (2 : ℝ) ≤ size K := by
    have : 2 ≤ size K := by
      simp only [size]; exact Nat.le_self_pow (by positivity) 2
    exact_mod_cast this
  have w260099 : 1 ≤ w234606 := by rw [hM]; nlinarith
  have w137697 : ((4 * A ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 * size K : ℕ) : ℝ) * Real.log X ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast w083233) (by linarith)).trans w513829
  push_cast at w137697
  clear w083233
  have hc : (0 : ℝ) < 2 ^ (β + 3) * a ^ 2 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    positivity
  have h2 : 4 * (A : ℝ) ^ 2 * (d + 2) * w234606 ≤ J / (2 ^ (β + 3) * a ^ 2) := by
    rw [le_div_iff₀ hc, hM]; linarith
  refine ⟨?_, h2, ?_⟩
  · have w462571 : (2 : ℕ) ≤ (m + 2) ^ size D :=
      (show 2 ≤ m + 2 by omega).trans (Nat.le_self_pow (by simp [size]) _)
    have : (2 : ℝ) ≤ ((m + 2) ^ size D : ℕ) := by exact_mod_cast w462571
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log X by linarith)
    linarith
  · have e2 : J / (2 ^ (β + 2) * a ^ 2) = 2 * (J / (2 ^ (β + 3) * a ^ 2)) := by
      rw [show β + 3 = β + 2 + 1 by omega, pow_succ]; field_simp; ring
    have e1 : J / (2 ^ (β + 1) * a ^ 2) = 4 * (J / (2 ^ (β + 3) * a ^ 2)) := by
      rw [show β + 3 = β + 1 + 2 by omega, pow_add]; field_simp; ring
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have w619423 : 8 * w234606 ≤ 4 * (A : ℝ) ^ 2 * (d + 2) * w234606 := by
      have w376869 : (8 : ℝ) ≤ 4 * (A : ℝ) ^ 2 * (d + 2) := by
        have h1 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ hA1
        have h0 : (0 : ℝ) ≤ d := by positivity
        calc (8 : ℝ) = 4 * 1 * (0 + 2) := by norm_num
          _ ≤ 4 * (A : ℝ) ^ 2 * (d + 2) := by gcongr
      exact mul_le_mul_of_nonneg_right w376869 (by linarith)
    rw [e1, e2]; linarith

end w439130.V.w121505.w416015.w139989
