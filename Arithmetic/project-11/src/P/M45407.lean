import P.M04963
import P.M06157
import P.M74499

namespace w439130.w873140
open E w286904

section w177257
variable {x y a b : ℕ}
private theorem v908994 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem v315885 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem w968797 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem v637389 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := w968797 h' hab
  rw [pow_succ]
  omega
private theorem v330263 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := v637389 h (b := 0) le_rfl (Nat.zero_le a)
end w177257

private theorem w660243 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem w827161 {k x : ℕ} (hx : 1 ≤ x) (hk : k ≤ 2 ^ x) : w403962.w693281.w713114 k ≤ 2 ^ (9 * x + 23) := by
  have w475049 : k + 2 ≤ 2 ^ (x + 1) := v637389 hk (show 2 ≤ 2 ^ 1 by norm_num) hx
  have w456038 : k + 1 ≤ 2 ^ (x + 1) := v330263 hk
  have c : 16 ≤ 2 ^ 4 := by norm_num
  exact w968797 (v908994 (v908994 (show 32 ≤ 2 ^ 5 by norm_num) (v315885 w456038 2)) (v637389 (v637389
    (v908994 (v908994 (show 128 ≤ 2 ^ 7 by norm_num) (v315885 w475049 2)) (v315885 w475049 5)) (v908994 c (v315885 w475049 5)) (by omega))
    (v908994 c (v315885 w456038 3)) (by omega))) (by omega)

theorem w841800 {l : ℕ} (hl : 16 ≤ l) : 4 * l ≤ w671148 l ∧ 4 * (w671148 l + 1) ≤ 2 ^ l := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 8 := ⟨l - 8, by omega⟩
  have h := w660243 j
  rw [w671148, show j + 8 - 3 = j + 5 from rfl, pow_add, pow_add]
  omega

theorem w673300 {l : ℕ} (hl : 16 ≤ l) : w995894 l ≤ 2 ^ (10 * (l * (w671148 l + 1))) := by
  obtain ⟨h₁, h₂⟩ := w841800 hl
  have hN : w649828 l ≤ 2 ^ (1 + l + l * 2) :=
    v908994 (show 16 * l + 34 ≤ 2 ^ (1 + l) by rw [pow_add]; omega) (v315885 (show w671148 l + 1 ≤ 2 ^ l by omega) 2)
  unfold w995894 w846084.w858573
  generalize w671148 l = m at *
  refine w968797 (v908994 (v908994 (v908994 (show 2 * (m + 1) + 2 ≤ 2 ^ l by omega) hN)
    ((Nat.factorial_le_pow _).trans (v315885 (show 2 * m ≤ 2 ^ l by omega) _))) (v315885 (v330263 hN) _)) ?_
  have : 2 * m ≤ l * m := Nat.mul_le_mul_right m (by omega)
  nlinarith

theorem v022012 {d P : ℕ} (hP : 2 ≤ P) (hd : d + 1 ≤ P) :
    w403962.w693281.w713114 (v896959.w500368 d (88 * P) 4 (800 * P) (w671148 (800 * P)) (w995894 (800 * P))) ≤
      2 ^ (2 ^ 17 * (P * (w671148 (800 * P) + 1))) := by
  obtain ⟨h₁, h₂⟩ := w841800 (show 16 ≤ 800 * P by omega)
  have hκ := w673300 (show 16 ≤ 800 * P by omega)
  rw [mul_assoc 800] at hκ
  unfold v896959.w500368 v896959.w355979 v896959.w354531
  generalize w995894 (800 * P) = κ at *
  generalize w671148 (800 * P) = m at *
  have u : P * 6401 ≤ P * (m + 1) := Nat.mul_le_mul_left P (by omega)
  have h₃ : (3 + d) * (d + 1) ≤ P * (m + 1) := (mul_comm _ _).trans_le (Nat.mul_le_mul hd (by omega))
  have hT := v908994 (v908994 (show 8 ≤ 2 ^ 3 by norm_num) (v315885 (show m + 1 ≤ 2 ^ (800 * P) by omega) 2))
    (w660243 (800 * P + 4 + 1))
  have hG := v908994 (w968797 (v315885 (v908994 (show 8 ≤ 2 ^ 3 by norm_num) (w660243 d)) (d + 1)) h₃) (v330263 hκ)
  have hk := v908994 (v908994 (v908994 (show 100 ≤ 2 ^ 7 by norm_num) (w660243 d)) (v315885 (w660243 (88 * P)) 4))
    ((add_comm _ _).trans_le (v637389 hG hT (by omega)))
  exact w968797 (w827161 (by omega) hk) (by omega)

theorem w915111 {a s n k P : ℕ} (hP : 2 ≤ P) (hs : s ≤ P) (ha : a ≤ 2 ^ 15 * P ^ 3) (hn : 0 < n)
    (hn' : 4 * n ≤ 2 ^ (800 * P)) (hk : k ≤ 2 ^ (2 ^ 17 * (P * n))) :
    w761092 w257939 a s n k ≤ 2 ^ (2 ^ 85 * (P ^ 7 * n ^ 2 * n)) := by
  simp only [w761092, w564828.w935577, w262951, w693083, w564828.w783123]
  obtain ⟨c, hc, c₁⟩ : ∃ c, (2 * s + 3) * ((4 * s + 2) * a) = c ∧ c ≤ 2 ^ 20 * P ^ 5 := by
    refine ⟨_, rfl, (Nat.mul_le_mul (show _ ≤ 4 * P by omega) (Nat.mul_le_mul (show _ ≤ 8 * P by omega) ha)).trans_eq ?_⟩
    ring
  rw [hc]
  have w110838 : n ≤ 2 ^ (800 * P) := by omega
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P hn
  have w648140 : P * n ≤ P * n * P := Nat.le_mul_of_pos_right _ (by omega)
  have w670006 := v315885 hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (2 ^ 21 * (P * n)) :=
    w968797 (v637389 (v908994 (show 2 ≤ 2 ^ 1 by norm_num) (v908994 (show 1000 ≤ 2 ^ 10 by norm_num) w670006))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) ≤ 2 ^ (2 ^ 45 * (P ^ 7 * n ^ 2)) := by
    have h₁ : (4 * s + 14) * (c * n) ≤ 11 * 2 ^ 20 * (P * n * P ^ 5) :=
      (Nat.mul_le_mul (show _ ≤ 11 * P by omega) (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    have h₂ : P * n ≤ P * n * P ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
    have h₃ : (4 * s + 14) * (c * n) + 10 * (s + 2) ≤ 2 ^ 24 * (P * n * P ^ 5) := by omega
    exact w968797 (v315885 hX _) ((Nat.mul_le_mul_left _ h₃).trans_eq (by ring))
  have hE : w673512 s (1000 * k ^ 8) ≤ 2 ^ (2 ^ 25 * (P * n * P)) :=
    w968797 (v315885 hX _) ((Nat.mul_le_mul_left _ (show 4 * s + 12 ≤ 16 * P by omega)).trans_eq (by ring))
  have w492572 : 0 < P ^ 7 * n ^ 2 := by positivity
  have hD : w885786 c n (w673512 s (1000 * k ^ 8)) ≤ 2 ^ (2 ^ 49 * (P ^ 7 * n ^ 2)) := by
    have hb := v908994 (c₁.trans (v908994 (le_refl (2 ^ 20)) (v315885 (w660243 P) 5))) w110838
    have hd : w879222 (c * n) ^ 2 ≤ 2 ^ 13 * P :=
      (w042108 (v908994 (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 2 ^ 10 * P := by
      have := (Nat.log_mono_right (b := 2) w110838).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * w879222 (c * n) ^ 2 ≤ 2 ^ 43 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul c₁ hl)) hd).trans_eq (by ring)
    have h₂ := w968797 (b := 2 ^ 28 * (P * n * P)) (v908994 (v908994 (v908994 (v908994 (show 128 ≤ 2 ^ 7 by norm_num)
      (v315885 w110838 3)) (hd.trans (w660243 _))) (v315885 hb 4)) (v315885 hE 4)) (by omega)
    have h₃ : 2 ^ 28 * (P * n * P) * (c * n) ≤ 2 ^ 48 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    exact w968797 (v908994 (v908994 (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (v315885 h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) = R at hR ⊢
  generalize w885786 c n (w673512 s (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 7 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  have w₂ : P * n ≤ P ^ 7 * n ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) P) (Nat.le_self_pow two_ne_zero n)
  generalize P ^ 7 * n ^ 2 = W at *
  have hQ := w968797 (b := 2 ^ 62 * W) (v908994 (v315885 (v908994 (show 100 ≤ 2 ^ 7 by norm_num)
    (v315885 (v908994 (v330263 hR) (v315885 hD 2)) 3)) 200) (v315885 (show 3 ≤ 2 ^ 2 by norm_num) (100 * n ^ 2))) (by omega)
  have hL : w257939 n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 83 * (W * n)) :=
    w968797 (v315885 hQ _) ((Nat.mul_le_mul_left _ (w819447 hn)).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W hn
  exact w968797 (v315885 (v908994 (v908994 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) w670006) (v330263 (v908994 (v330263 hL) hR))) 2)
    (by omega)

theorem w074548 : w349787 := by
  intro d t
  obtain ⟨P, w188036⟩ : ∃ P, P = 2 ^ d * (t + 2) := ⟨_, rfl⟩
  have el : v896959.w900349 4 d t = 800 * P := by rw [v896959.w900349, w188036]; ring
  have w485201 : v896959.w807948 d t = 88 * P := by rw [v896959.w807948, w188036]; ring
  have hd : 2 * (d + 1) ≤ P := w188036 ▸ (mul_comm _ _).trans_le (Nat.mul_le_mul Nat.lt_two_pow_self (by omega))
  have hk := v022012 (d := d) (P := P) (by omega) (by omega)
  obtain ⟨-, hn⟩ := w841800 (show 16 ≤ 800 * P by omega)
  have ha : (17 + 3 * (88 * P) ^ 2) * d ≤ 2 ^ 15 * P ^ 3 := by
    have : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact (Nat.mul_le_mul (show _ ≤ 2 ^ 15 * P ^ 2 by rw [mul_pow]; omega) (show d ≤ P by omega)).trans_eq (by ring)
  have hB := w915111 (s := d + 1) (n := w671148 (800 * P) + 1) (by omega) (by omega) ha (Nat.succ_pos _) hn hk
  simp only [w289005, w253516, w929288, w426294, w882494, v896959.w466947, w403962.w525494.w316249, w403962.w525494.w859182, el, w485201]
  rw [mul_assoc 2500, ← w188036]
  generalize w761092 w257939 _ _ _ _ = B at hB ⊢
  generalize w403962.w693281.w713114 _ = k at hk ⊢
  have n0 : 0 < w671148 (800 * P) + 1 := Nat.succ_pos _
  generalize w671148 (800 * P) + 1 = n at *
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P n0
  have w : P * n ≤ P ^ 7 * n ^ 2 * n :=
    Nat.mul_le_mul_right n ((Nat.le_self_pow (by norm_num) P).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have w110838 : n ≤ 2 ^ (800 * P) := by omega
  have top : 2 ^ 86 * (P ^ 7 * n ^ 2 * n) ≤ 2 ^ (2500 * P) :=
    w968797 (v908994 (le_refl (2 ^ 86)) (v908994 (v908994 (v315885 (w660243 P) 7) (v315885 w110838 2)) w110838)) (by omega)
  generalize P ^ 7 * n ^ 2 * n = V at *
  have c : 100 ≤ 2 ^ 7 := by norm_num
  have hC := v908994 (w660243 (88 * P)) (v908994 c ((add_comm _ _).trans_le (v637389
    (v908994 (w660243 (d + 1)) (v315885 (w660243 (88 * P)) 4)) (v908994 c (v315885 (w660243 (d + 1)) 3)) (by omega))))
  have h₁ := (add_comm _ _).trans_le (v637389 hB hC (by omega))
  have h₂ := (add_comm _ _).trans_le (v637389 (v908994 (v330263 hB) hk) h₁ (by omega))
  exact w968797 (v330263 h₂) (le_trans (by omega) top)

end w439130.w873140
