import P.M57823
import P.M51623

namespace w403962.w926509
open w439130 w439130.v447140 w439130.w873140

section w177257
variable {x y a b : ℕ}
private theorem v908994 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem v315885 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem w968797 (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right
    two_pos hab)
private theorem v637389 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := w968797 h' hab
  rw [pow_succ]
  omega
private theorem v330263 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := v637389 h (b := 0) le_rfl
    (Nat.zero_le a)
end w177257

private theorem w660243 (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem w641949 {n k P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (w110838 : n ≤ 2 ^ (5 * P))
    (hk : k ≤ 2 ^ (45 * (P * n))) : w761092 w257939 3 2 n k ≤ 2 ^ (2 ^ 51 * (P ^ 2 * n ^ 2 *
        n)) := by
  simp only [w761092, w564828.w935577, w262951, w693083, w564828.w783123]
  rw [show (2 * 2 + 3) * ((4 * 2 + 2) * 3) = 210 from rfl]
  have u : 26 * P ≤ P * n := by nlinarith
  have v : 3 * (P * n * n) ≤ P ^ 2 * n ^ 2 := by nlinarith [Nat.zero_le (P * n * n)]
  have v' : P * n ≤ P * n * n := Nat.le_mul_of_pos_right _ (by omega)
  have w670006 := v315885 hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (361 * (P * n)) :=
    w968797 (v637389 (v908994 (show 2 ≤ 2 ^ 1 by norm_num) (v908994 (show 1000 ≤ 2 ^ 10 by norm_num) w670006))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) ≤ 2 ^ (1668542 *
      (P * n * n)) :=
    w968797 (v315885 hX _) ((Nat.mul_le_mul_left _ (show _ ≤ 4622 * n by omega)).trans_eq (by ring))
  have hE : w673512 2 (1000 * k ^ 8) ≤ 2 ^ (7220 * (P * n)) := w968797 (v315885 hX _) (by omega)
  have hD : w885786 210 n (w673512 2 (1000 * k ^ 8)) ≤ 2 ^ (2130000 * (P ^ 2 * n ^ 2))
      := by
    have hb := v908994 (show 210 ≤ 2 ^ 8 by norm_num) w110838
    have hd : w879222 (210 * n) ^ 2 ≤ 78 * P :=
      (w042108 (v908994 (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 6 * P := by
      have := (Nat.log_mono_right (b := 2) w110838).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : 210 * (Nat.log 2 n + 2) * n ^ 2 * w879222 (210 * n) ^ 2 ≤ 98280 * (P ^ 2 * n ^ 2)
        :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)) hd).trans_eq (by ring)
    have h₂ := w968797 (b := 28890 * (P * n)) (v908994 (v908994 (v908994 (v908994 (show 128 ≤ 2 ^ 7 by
        norm_num)
      (v315885 w110838 3)) (hd.trans (w660243 _))) (v315885 hb 4)) (v315885 hE 4)) (by omega)
    have h₃ : 28890 * (P * n) * (210 * n) = 6066900 * (P * n * n) := by ring
    exact w968797 (v908994 (v908994 (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁))
        (v315885 h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) = R at hR ⊢
  generalize w885786 210 n (w673512 2 (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 2 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  generalize P ^ 2 * n ^ 2 = W at *
  have hQ := w968797 (b := 2 ^ 32 * W) (v908994 (v315885 (v908994 (show 100 ≤ 2 ^ 7 by norm_num)
    (v315885 (v908994 (v330263 hR) (v315885 hD 2)) 3)) 200) (v315885 (show 3 ≤ 2 ^ 2 by norm_num) (100
        * n ^ 2))) (by omega)
  have hK : E.w969710.v533259 n * 530 ≤ 2 ^ 17 * n := by
    unfold E.w969710.v533259 w847092
    omega
  have hL : w257939 n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 49 * (W * n)) :=
    w968797 (v315885 hQ _) ((Nat.mul_le_mul_left _ hK).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W (by omega)
  exact w968797 (v315885 (v908994 (v908994 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) w670006) (v330263 (v908994
      (v330263 hL) hR))) 2)
    (by omega)

theorem w431419 {n d t P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (w110838 : n ≤ 2 ^ (5 * P)) (hd : d ≤ 2 ^ P)
    (hdt : d * (t + 1) ≤ 2 ^ P) : w002529 n d (w149115 t) ≤ 2 ^ (45 * (P * n)) := by
  have u : 26 * P ≤ P * n := by nlinarith
  have he : w886195 n d (w149115 t) ≤ 2 ^ (9 + 5 * P + P + P) :=
    (show w886195 n d (w149115 t) = 384 * n * d * (d * (t + 1)) by unfold w886195 w149115; ring).trans_le
      (v908994 (v908994 (v908994 (show 384 ≤ 2 ^ 9 by norm_num) w110838) hd) hdt)
  have w809400 := v908994 (show 4 ≤ 2 ^ 2 by norm_num) w110838
  have hE : w909624 (2 * (n - 1)) (w886195 n d (w149115 t)) ≤ 2 ^ (44 * (P * n)) :=
    w968797 (v315885 (w968797 (b := 11 * P) ((show _ ≤ _ + 4 * n by omega).trans (v637389 he w809400 (by
        omega))) (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hK : w356611 n d (w149115 t) ≤ 2 ^ (44 * (P * n)) :=
    w968797 (v908994 (v908994 ((Nat.sub_le d 1).trans hd) ((show n + 2 ≤ 4 * n by omega).trans w809400))
        (v330263 he)) (by omega)
  have h₁ := w968797 (b := 44 * (P * n)) w809400 (by omega)
  have h₂ := w968797 (b := 44 * (P * n)) he (by omega)
  have h₃ := w968797 (b := 44 * (P * n)) (v908994 (show 8 ≤ 2 ^ 3 by norm_num) (v330263 (v330263 hd)))
      (by omega)
  refine w968797 (a := 44 * (P * n) + 5) ?_ (by omega)
  unfold w002529 w885794
  rw [pow_add]
  omega

theorem w978737 :
    w006371 fun d t => 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5) := by
  intro d t hd f h₁ h₂ α h₃ x y hy hC
  refine w730895 _ (w160844 (J₀ := w761092 w257939 3 2) (Q :=
      w761092 w257939 3 2)
    (fun n d t hn _ => w794403 (Fin 3) Unit (Fin 2) n 2 3 _ (by simp) (by simp) (by simp) (by
        norm_num)
      (w295436 n d t).2.1 (by omega) (w295436 n d t).1 (by
          have := (w295436 n d t).2.1; omega))
    w369220 w294477 w952621) d t hd f h₁ h₂ α h₃ x y hy
        (le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) ?_) hC)
  · have hdt := (Nat.lt_pow_succ_log_self one_lt_two (d * (t + 1))).le
    have d₁ : d ≤ d * (t + 1) := Nat.le_mul_of_pos_right d t.succ_pos
    have t₁ : t + 1 ≤ d * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have l₁ : 1 ≤ Nat.log 2 d := Nat.log_pos one_lt_two hd
    have l₂ : Nat.log 2 d ≤ Nat.log 2 (d * (t + 1)) := Nat.log_mono_right d₁
    have sq : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ t.succ_pos
    obtain ⟨P, w188036⟩ : ∃ P, P = Nat.log 2 (d * (t + 1)) + 2 := ⟨_, rfl⟩
    have hP : 3 ≤ P := by omega
    replace hdt : d * (t + 1) ≤ 2 ^ P := w968797 hdt (by omega)
    have n₁ : 26 ≤ w591814 d t := by unfold w591814; nlinarith
    have n₂ : w591814 d t ≤ 12 * P * (t + 1) ^ 2 := by unfold w591814; nlinarith
    have w110838 : w591814 d t ≤ 2 ^ (5 * P) := w968797 (n₂.trans (v908994 (v908994 (show 12 ≤ 2 ^ 4 by
        norm_num) (w660243 P))
      (v315885 (t₁.trans hdt) 2))) (by omega)
    have hk := w431419 hP n₁ w110838 (d₁.trans hdt) hdt
    have hB := w641949 hP n₁ w110838 hk
    have top : P ^ 2 * w591814 d t ^ 2 * w591814 d t ≤ 1728 * ((t + 1) ^ 6 * P ^ 5) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n₂ 2)) n₂).trans_eq (by ring)
    have low : P * w591814 d t ≤ P ^ 2 * w591814 d t ^ 2 * w591814 d t :=
      Nat.mul_le_mul_right _ ((Nat.le_self_pow two_ne_zero P).trans (Nat.le_mul_of_pos_right _ (by
          positivity)))
    have u : 26 * P ≤ P * w591814 d t := by nlinarith
    have w451989 : d + 4 ≤ 2 ^ (P + 1) := v637389 (d₁.trans hdt) (show 4 ≤ 2 ^ 2 by norm_num) (by omega)
    have d₂ : d + 2 ≤ 2 ^ (P + 1) := by omega
    change _ ≤ 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5)
    rw [← w188036, mul_assoc]
    exact w968797 (v908994 w451989 (v637389 (v908994 (v330263 (v908994 (v330263 (v637389 hB hB le_rfl)) (v315885
        (v330263 hk) 2)))
      (v315885 d₂ 2)) (v908994 (v908994 (show 8 ≤ 2 ^ 3 by norm_num) d₂) (t₁.trans hdt)) (by omega)))
          (by omega)
  · have : v804937 f = ((∑ i ∈ f.support, |f.coeff i| : ℤ) : ℝ) := by simp [v804937]
    rw [this]
    exact add_nonneg zero_le_one (Real.log_intCast_nonneg _)

end w403962.w926509
