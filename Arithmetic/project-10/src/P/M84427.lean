import P.M09223

namespace w439130.w564828
open E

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

theorem w562473 {b n k B κ ε : ℕ} (hB : b + 3 ≤ B) (hn : 4 ≤ n) (hnb : n ≤ b) (hk : k ≤ 2 ^ κ)
    (hε : 2 * κ + b * b + 3 * b + 60 ≤ ε) : w497490.w472919 b n k ≤ 2 ^ (19 * (n ^ 2 * B * ε * B)) := by
  have w583709 : 2 * b ≤ 2 ^ b := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have : c < 2 ^ c := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  have w914570 : 2 * b ≤ 2 ^ ε := w968797 w583709 (by omega)
  have hE : 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) ≤ 2 ^ ε :=
    w968797 (v908994 (v908994 (v908994 (show 100 ≤ 2 ^ 7 by norm_num) (show b + 1 ≤ 2 ^ b by omega)) hk)
      (v330263 (v908994 (v908994 (v908994 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) (v315885 (show b ≤ 2 ^ b by omega) 2))
        (v315885 w583709 b)) hk))) (by omega)
  simp only [w497490.w472919]
  generalize 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) = E at hE
  have w399339 : n ≤ 2 ^ ε := by omega
  have hA : 4 * n * (5 + (b + 2) * E + 2 * b) ≤ 2 ^ (4 * ε) := by
    have h₁ : (b + 2) * E ≤ 2 ^ (ε + ε) := v908994 (by omega) hE
    have h₂ : 5 + (b + 2) * E ≤ 2 ^ (ε + ε + 1) :=
      (add_comm _ _).trans_le (v637389 h₁ (show 5 ≤ 2 ^ 3 by norm_num) (by omega))
    exact w968797 (v908994 (v908994 (show 4 ≤ 2 ^ 2 by norm_num) w399339) (v637389 h₂ w914570 (by omega))) (by omega)
  generalize 4 * n * (5 + (b + 2) * E + 2 * b) = A at hA
  have w641148 : 16 * ε ≤ n ^ 2 * B * ε :=
    Nat.mul_le_mul_right ε ((Nat.pow_le_pow_left hn 2).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hH : (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) ≤ 2 ^ (8 * (n ^ 2 * B * ε)) := by
    refine w968797 (v315885 (v908994 (v315885 (show 3 ≤ 2 ^ 2 by norm_num) _) (v315885 hE _)) _) ?_
    have h₁ : 2 * (25 + b) + ε * (b + 2) ≤ ε * B :=
      le_trans (by rw [show b + 3 = b + 2 + 1 from rfl, mul_add_one]; omega) (Nat.mul_le_mul_left ε hB)
    exact (Nat.mul_le_mul_right _ h₁).trans_eq (by ring)
  generalize (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) = H at hH
  generalize n ^ 2 * B * ε = W at w641148 hH
  have hY : 7 * n * H * b * E ^ 3 * A ^ 2 ≤ 2 ^ (9 * W) :=
    w968797 (v908994 (v908994 (v908994 (v908994 (v908994 (show 7 ≤ 2 ^ 3 by norm_num) w399339) hH) (show b ≤ 2 ^ ε by omega))
      (v315885 hE 3)) (v315885 hA 2)) (by omega)
  have h₁ : 9 * W * (2 * b) ≤ 18 * (W * B) := (Nat.mul_le_mul_left _ (show 2 * b ≤ 2 * B by omega)).trans_eq (by ring)
  have h₂ : W ≤ W * B := Nat.le_mul_of_pos_right _ (by omega)
  exact w968797 (v637389 (v908994 (v908994 (v908994 (v908994 (v908994 (show 100 ≤ 2 ^ 7 by norm_num)
    (show b ≤ 2 ^ ε by omega)) w399339) (v315885 hE 3)) hA) (v315885 hY (2 * b))) (show 100 ≤ 2 ^ 7 by norm_num) (by omega))
    (by omega)

theorem w600795 {n : ℕ} (hn : 65 ≤ n) : 200 * w999802.w955692 n ≤ 2 ^ 24 * (n * n * n) := by
  have q : 65 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hb : w999802.w885132 n ≤ 112 * (n * n) := by
    have h₁ : (108 * n + 72) * (n + 1) = 108 * (n * n) + 180 * n + 72 := by ring
    have h₂ : w487940 2000 n ≤ n + 2000 := by unfold w487940; omega
    unfold w999802.w885132
    omega
  have hc : w999802.w102892 n ≤ 233 * n := by unfold w999802.w102892; omega
  have h₁ : w999802.w885132 n * w999802.w102892 n ≤ 26096 * (n * n * n) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
  unfold w999802.w955692
  omega

theorem w366352 {a n k u : ℕ} (hn : 65 ≤ n) (ha : 0 < a) (hu : n ≤ u) (han : a * n ≤ 1803 * u)
    (hk : k ≤ 2 ^ (48 * u)) : w761092 a 2 n k + 2 ≤ 2 ^ (2 ^ 103 * (u ^ 4 * n ^ 5)) := by
  have w916375 : 65 * u ≤ u * u := Nat.mul_le_mul_right u (hn.trans hu)
  have w670006 := v315885 hk 8
  simp only [w761092, w935577, w262951, w693083, v599322.w384688]
  have hR : w783123 ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) ≤ 2 ^ (1160642560 * (u * u)) := by
    have h₁ : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (385 * u) :=
      w968797 (v637389 (v908994 (show 2 ≤ 2 ^ 1 by norm_num) (v908994 (show 1000 ≤ 2 ^ 10 by norm_num) w670006))
        (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
    have h₂ : (4 * 2 + 14) * ((2 * 2 + 3) * ((4 * 2 + 2) * a) * n) + 10 * (2 + 2) ≤ 3014656 * u := by
      have : (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = 70 * (a * n) := by ring
      omega
    exact w968797 (v315885 h₁ _) ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))
  generalize w783123 ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) = R at hR
  obtain ⟨b, hb, b₁, b₂⟩ : ∃ b, (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = b ∧ n ≤ b ∧ b + 3 ≤ 2 ^ 17 * u := by
    have : n ≤ a * n := Nat.le_mul_of_pos_left n ha
    exact ⟨70 * (a * n), by ring, by omega, by omega⟩
  rw [hb]
  have w128421 : b * b ≤ 2 ^ 34 * (u * u) :=
    (Nat.mul_le_mul (show b ≤ 2 ^ 17 * u by omega) (show b ≤ 2 ^ 17 * u by omega)).trans_eq (by ring)
  have hF := w562473 (κ := 2 ^ 33 * (u * u)) (ε := 2 ^ 36 * (u * u)) (k := 20 * R ^ 4) b₂ (by omega) b₁
    (w968797 (v908994 (show 20 ≤ 2 ^ 5 by norm_num) (v315885 hR 4)) (by omega)) (by omega)
  generalize w497490.w472919 b n (20 * R ^ 4) = F at hF
  rw [show n ^ 2 * (2 ^ 17 * u) * (2 ^ 36 * (u * u)) * (2 ^ 17 * u) = 2 ^ 70 * (u * u * (u * u * n ^ 2)) by ring] at hF
  have w₁ : u * u ≤ u * u * (u * u * n ^ 2) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by positivity))
  have w₂ : u * u * (u * u * n ^ 2) * (n * n * n) = u ^ 4 * n ^ 5 := by ring
  generalize u * u * (u * u * n ^ 2) = W at hF w₁ w₂
  have hQ : 100 * (2 * R * F) ^ 3 ≤ 2 ^ (2 ^ 76 * W) :=
    w968797 (v908994 (show 100 ≤ 2 ^ 7 by norm_num) (v315885 (v908994 (v908994 (show 2 ≤ 2 ^ 1 by norm_num) hR) hF) 3))
      (by omega)
  have w₃ : W ≤ u ^ 4 * n ^ 5 := w₂ ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have hL : (100 * (2 * R * F) ^ 3) ^ (200 * w999802.w955692 n) ≤ 2 ^ (2 ^ 100 * (u ^ 4 * n ^ 5)) :=
    w968797 (v315885 hQ _) ((Nat.mul_le_mul_left _ (w600795 hn)).trans_eq (by rw [← w₂]; ring))
  generalize u ^ 4 * n ^ 5 = V at w₃ hL
  exact w968797 (v637389 (v315885 (v908994 (v908994 (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) w670006)
    (v330263 (v908994 (v330263 hL) hR))) 2) (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)

theorem w410714 : w085908 := by
  intro hS j hj
  have hk := hS j hj
  have w714738 : 64 ≤ depth j := (show 64 = 2 ^ 6 from rfl).trans_le
    (Nat.pow_le_pow_right two_pos (show 6 ≤ w100910 j by unfold w100910; omega))
  have w475316 : depth j ^ 9 ≤ 2 ^ (w100910 j * 9) := v315885 le_rfl 9
  have w211120 : (depth j + 1) ^ 9 ≤ 2 ^ (1 + w100910 j * 9) := by
    have h := Nat.pow_le_pow_left (show 64 * (depth j + 1) ≤ 65 * depth j by omega) 9
    rw [mul_pow, mul_pow] at h
    refine le_trans ?_ (v908994 (show 2 ≤ 2 ^ 1 by norm_num) w475316)
    omega
  have w437510 : j ^ 4 ≤ 2 ^ (14 + j / 11 * 4) := by
    have h₁ : j / 11 < 2 ^ (j / 11) := Nat.lt_two_pow_self
    refine (Nat.pow_le_pow_left (show j ≤ 11 * 2 ^ (j / 11) by omega) 4).trans ?_
    rw [mul_pow]
    exact v908994 (by norm_num) (v315885 le_rfl 4)
  have main := w366352 (a := 3 * v776834 j + 5) (n := depth j + 1) (u := j * (depth j + 1)) (k := size j)
    (by omega) (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    ((Nat.mul_le_mul_right _ (show 3 * v776834 j + 5 ≤ 1803 * j by unfold v776834; omega)).trans_eq (mul_assoc _ _ _))
    (hk.trans_eq (by rw [mul_assoc]))
  refine w968797 main ?_
  rw [show (j * (depth j + 1)) ^ 4 * (depth j + 1) ^ 5 = j ^ 4 * (depth j + 1) ^ 9 by ring]
  exact w968797 (b := 36 * j + 107) (v908994 (le_refl (2 ^ 103)) (v908994 w437510 w211120)) (by unfold w100910; omega)

end w439130.w564828
