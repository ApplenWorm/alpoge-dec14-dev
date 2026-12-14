module
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580.Field.v690086.w451492

theorem w988879 {M a c : ℕ} (hM : 1 ≤ M) (hc : 1000 * (a + 2) * M ≤ c) :
    (M + 1) * (21 * a + 132) ≤ c := by
  nlinarith [Nat.mul_le_mul_left a hM]

set_option maxHeartbeats 800000 in
theorem w937378 {T β N R G' w452652 w053045 B₁ B₂ w809109 : ℝ} {c c₁ w591178 k : ℕ}
    (hT : 2 ≤ T) (w916902 : 1 ≤ w809109) (w798550 : w809109 ^ 10 ≤ T) (hβ : T ^ c ≤ β) (hR : 1 ≤ R) (w508006 : R ^ c ≤ β)
    (hN1 : 1 ≤ N) (hN : N ≤ (T ^ 20) ^ c₁ + 1) (w732275 : 1 ≤ G') (hG' : Real.log (β * G') ≤ T ^ 20)
    (w772902 : w591178 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (w591178 + 2) * (k + 2) * (c₁ + 2) ≤ c) (hc₁ : 100 ≤ c₁)
    (w851138 : 0 ≤ B₁) (hB₁ : B₁ ≤ (N * T ^ k) ^ (c₁ + 2)) (w200415 : 0 ≤ B₂) (hB₂ : B₂ ≤ (N * T ^ k) ^ (c₁ + 2))
    (w875345 : 1 ≤ w452652) (hRs : w452652 ≤ (N * R * T ^ 20) ^ w591178 + (T ^ k) ^ (c₁ + 110)) (w491672 : 0 ≤ w053045)
    (hBs : w053045 ≤ N * G' + (N * R * T ^ 20) ^ w591178 + β * (T ^ k) ^ c₁) :
    2 * (N * R * T ^ 20 * Real.log (β * G')) ^ w591178 + 2 * B₁ + B₂ +
        100 * w809109 * w452652 * Real.log (100 * w452652 / ((T ^ k) ^ 20)⁻¹) +
        100 * w809109 ^ 3 * (22 * w452652 + 56) * Real.log (100 * w809109 * (22 * w452652 + 56) *
          (2 * w053045 + 2 * B₁ + 100 * w809109 * w452652 * Real.log (100 * w452652 / ((T ^ k) ^ 20)⁻¹) + B₂ + 3) / ((T ^ k) ^ 20)⁻¹) ^ 2 ≤
      N * β := by
  simp only [div_inv_eq_mul]
  have w857782 : (1:ℝ) ≤ T := by linarith
  have w404670 : (0:ℝ) ≤ T := by linarith
  have w195375 : (1:ℝ) ≤ β := le_trans (one_le_pow₀ w857782) hβ
  have w814361 : (0:ℝ) ≤ β := by linarith
  have w221876 : (0:ℝ) ≤ R := by linarith
  have w595136 : (0:ℝ) ≤ N := by linarith
  have w628739 : (0:ℝ) ≤ w809109 := by linarith
  have w406622 : (0:ℝ) ≤ w452652 := by linarith
  have w369139 : (0:ℝ) ≤ G' := by linarith
  obtain ⟨M0, w646646⟩ : ∃ M0 : ℕ, M0 = (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  have w888974 : k + 2 ≤ M0 := by rw [w646646]; nlinarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = T ^ M0 * R := ⟨_, rfl⟩
  have w171548 : 1 ≤ T ^ M0 := one_le_pow₀ w857782
  have hg1 : 1 ≤ g := by rw [hg]; exact one_le_mul_of_one_le_of_one_le w171548 hR
  have hg0 : 0 ≤ g := by linarith
  have w137398 : ∀ j, j ≤ M0 → T ^ j ≤ g := fun j hj => by
    rw [hg]
    calc T ^ j ≤ T ^ M0 := pow_le_pow_right₀ w857782 hj
      _ ≤ T ^ M0 * R := le_mul_of_one_le_right (by linarith) hR
  have w073579 : R ≤ g := by rw [hg]; exact le_mul_of_one_le_left w221876 w171548
  have w835784 : T ≤ g := by simpa using w137398 1 (by omega)
  have w154701 : (100:ℝ) ≤ g := by
    have h2 : (2:ℝ) ^ 7 ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    have := w137398 7 (by omega)
    norm_num at h2; linarith
  have hgp : ∀ a b : ℕ, a ≤ b → g ^ a ≤ g ^ b := fun a b h => pow_le_pow_right₀ hg1 h
  have w097165 : ∀ a : ℕ, 1 ≤ g ^ a := fun a => one_le_pow₀ hg1
  have hgn : ∀ n : ℕ, (n:ℝ) ≤ g ^ n := fun n => by
    have h1 := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) n
    have h2 : (2:ℝ) ^ n ≤ g ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    norm_num at h1; linarith
  have hN' : N ≤ T ^ (20 * c₁ + 1) := by
    have e1 : (T ^ 20) ^ c₁ = T ^ (20 * c₁) := by rw [← pow_mul]
    have e2 : T ^ (20 * c₁ + 1) = T ^ (20 * c₁) * T := pow_succ _ _
    have h1 : (1:ℝ) ≤ T ^ (20 * c₁) := one_le_pow₀ w857782
    have h2 := mul_le_mul_of_nonneg_left hT (by linarith : (0:ℝ) ≤ T ^ (20 * c₁))
    rw [e2]; rw [e1] at hN; linarith
  have w762611 : N ≤ g := hN'.trans (w137398 _ (by omega))
  have w787238 : T ^ 20 ≤ g := w137398 20 (by omega)
  have w081952 : 1 ≤ β * G' := one_le_mul_of_one_le_of_one_le w195375 w732275
  have w262360 : 0 ≤ Real.log (β * G') := Real.log_nonneg w081952
  have w859586 : Real.log (β * G') ≤ g := hG'.trans w787238
  have w975858 : N * R * T ^ 20 ≤ g ^ 3 := by
    calc N * R * T ^ 20 ≤ g * g * g := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ 3 := by ring
  have hA : 2 * (N * R * T ^ 20 * Real.log (β * G')) ^ w591178 ≤ g ^ (21 * w591178 + 131) := by
    have h1 : N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 4 := by
      calc N * R * T ^ 20 * Real.log (β * G') ≤ g ^ 3 * g := by
            gcongr
            all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
        _ = g ^ 4 := by ring
    have h2 : (N * R * T ^ 20 * Real.log (β * G')) ^ w591178 ≤ g ^ (4 * w591178) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 w591178
    have h3 : g ^ (4 * w591178 + 1) = g ^ (4 * w591178) * g := pow_succ _ _
    have h4 := hgp (4 * w591178 + 1) (21 * w591178 + 131) (by omega)
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (4 * w591178))
    linarith
  have w789047 : 2 * B₁ + B₂ ≤ g ^ 3 := by
    have w690640 : N * T ^ k ≤ (T ^ (k + 2)) ^ 2 := by
      calc N * T ^ k ≤ T ^ (20 * c₁ + 1) * T ^ k := mul_le_mul_of_nonneg_right hN' (by positivity)
        _ = T ^ (20 * c₁ + 1 + k) := (pow_add T (20 * c₁ + 1) k).symm
        _ ≤ T ^ ((k + 2) * 2) := pow_le_pow_right₀ w857782 (by omega)
        _ = (T ^ (k + 2)) ^ 2 := by rw [pow_mul]
    have hP : (N * T ^ k) ^ (c₁ + 2) ≤ g ^ 2 := by
      calc (N * T ^ k) ^ (c₁ + 2) ≤ ((T ^ (k + 2)) ^ 2) ^ (c₁ + 2) :=
            pow_le_pow_left₀ (by positivity) w690640 _
        _ = (T ^ M0) ^ 2 := by rw [w646646]; ring
        _ ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) (w137398 M0 le_rfl) 2
    have h3 : g ^ 3 = g ^ 2 * g := pow_succ _ _
    have h5 := mul_le_mul_of_nonneg_left (by linarith : (3:ℝ) ≤ g) (pow_nonneg hg0 2)
    linarith
  have hB : 2 * B₁ + B₂ ≤ g ^ (21 * w591178 + 131) := w789047.trans (hgp _ _ (by omega))
  have w169846 : (N * R * T ^ 20) ^ w591178 ≤ g ^ (3 * w591178) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) w975858 w591178
  have w538211 : w452652 ≤ g ^ (3 * w591178 + 4) := by
    have h2 : (T ^ k) ^ (c₁ + 110) ≤ g ^ 3 := by
      calc (T ^ k) ^ (c₁ + 110) = T ^ (k * (c₁ + 110)) := by rw [← pow_mul]
        _ ≤ T ^ (M0 * 3) := pow_le_pow_right₀ w857782 (by rw [w646646]; nlinarith [Nat.mul_le_mul_left k hc₁])
        _ = (T ^ M0) ^ 3 := by rw [pow_mul]
        _ ≤ g ^ 3 := pow_le_pow_left₀ (by positivity) (w137398 M0 le_rfl) 3
    have h3 := hgp (3 * w591178) (3 * w591178 + 3) (by omega)
    have h4 := hgp 3 (3 * w591178 + 3) (by omega)
    have h5 : g ^ (3 * w591178 + 4) = g ^ (3 * w591178 + 3) * g := pow_succ _ _
    have w911673 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (pow_nonneg hg0 (3 * w591178 + 3))
    linarith
  have w147452 : (T ^ k) ^ 20 ≤ g ^ 20 := pow_le_pow_left₀ (by positivity) (w137398 k (by omega)) 20
  have w347298 : (1:ℝ) ≤ (T ^ k) ^ 20 := one_le_pow₀ (one_le_pow₀ w857782)
  have w494436 : w809109 ≤ g := (le_self_pow₀ w916902 (by norm_num : (10:ℕ) ≠ 0)).trans (w798550.trans w835784)
  set w778853 := 100 * w452652 * (T ^ k) ^ 20 with hX1
  have w668424 : 1 ≤ w778853 := by
    rw [hX1]; exact one_le_mul_of_one_le_of_one_le (by linarith) w347298
  have w831488 : Real.log w778853 ≤ g ^ (3 * w591178 + 25) := by
    calc Real.log w778853 ≤ w778853 := Real.log_le_self (by linarith)
      _ ≤ g * g ^ (3 * w591178 + 4) * g ^ 20 := by
          rw [hX1]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (3 * w591178 + 25) := by ring
  have w590891 : 0 ≤ Real.log w778853 := Real.log_nonneg w668424
  have w819175 : 0 ≤ 100 * w809109 * w452652 * Real.log w778853 := by positivity
  have hC : 100 * w809109 * w452652 * Real.log w778853 ≤ g ^ (6 * w591178 + 31) := by
    calc 100 * w809109 * w452652 * Real.log w778853 ≤ g * g * g ^ (3 * w591178 + 4) * g ^ (3 * w591178 + 25) := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (6 * w591178 + 31) := by ring
  have hC' : 100 * w809109 * w452652 * Real.log w778853 ≤ g ^ (21 * w591178 + 131) := hC.trans (hgp _ _ (by omega))
  have w219747 : w053045 ≤ g * G' + g ^ (3 * w591178) + β * g := by
    have h1 : (T ^ k) ^ c₁ ≤ g := by rw [← pow_mul]; exact w137398 _ (by rw [w646646]; nlinarith)
    linarith [mul_le_mul_of_nonneg_right w762611 w369139, mul_le_mul_of_nonneg_left h1 w814361]
  set Z := β * G' with w512847
  set w := g ^ (6 * w591178 + 31) with hw
  have hw1 : 1 ≤ w := w097165 _
  have w731111 : g ≤ w := by simpa using hgp 1 (6 * w591178 + 31) (by omega)
  have w567270 : G' ≤ Z := by
    have := mul_le_mul_of_nonneg_right w195375 w369139; rw [one_mul] at this; rw [w512847]; exact this
  have w073504 : β ≤ Z := by rw [w512847]; exact le_mul_of_one_le_right w814361 w732275
  set I := 2 * w053045 + 2 * B₁ + 100 * w809109 * w452652 * Real.log w778853 + B₂ + 3 with hI
  have w568827 : 3 ≤ I := by rw [hI]; linarith
  have hI' : I ≤ 11 * (w * Z) := by
    have e1 : g * G' ≤ w * Z := mul_le_mul w731111 w567270 w369139 (by linarith)
    have e2 : β * g ≤ w * Z := by
      have := mul_le_mul w073504 w731111 hg0 (by linarith : 0 ≤ Z); linarith [mul_comm Z w]
    have w694113 : g ^ (3 * w591178) ≤ w := hgp _ _ (by omega)
    have w033666 : g ^ 3 ≤ w := hgp _ _ (by omega)
    have w574061 : w ≤ w * Z := le_mul_of_one_le_right (by linarith) w081952
    have w727708 : 1 ≤ w * Z := one_le_mul_of_one_le_of_one_le hw1 w081952
    rw [hI]; linarith
  set Y := 100 * w809109 * (22 * w452652 + 56) * I * (T ^ k) ^ 20 with hY
  have w722820 : 1 ≤ Y := by
    rw [hY]
    have a1 : 1 ≤ 100 * w809109 := by linarith
    have a2 : 1 ≤ 22 * w452652 + 56 := by linarith
    have a3 : 1 ≤ I := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le a1 a2) a3) w347298
  have w099323 : Y ≤ g ^ (9 * w591178 + 59) * Z := by
    have a1 : 100 * w809109 ≤ g * g := mul_le_mul w154701 w494436 w628739 hg0
    have a2 : 22 * w452652 + 56 ≤ 78 * g ^ (3 * w591178 + 4) := by linarith
    calc Y ≤ (g * g) * (78 * g ^ (3 * w591178 + 4)) * (11 * (w * Z)) * g ^ 20 := by
          rw [hY]; gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 858 * ((g * g) * g ^ (3 * w591178 + 4) * w * g ^ 20 * Z) := by ring
      _ ≤ (g * g) * ((g * g) * g ^ (3 * w591178 + 4) * w * g ^ 20 * Z) := by
          apply mul_le_mul_of_nonneg_right (by linarith [mul_le_mul w154701 w154701 (by norm_num) hg0] : (858:ℝ) ≤ g * g)
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = g ^ (9 * w591178 + 59) * Z := by rw [hw]; ring
  have w146394 : Real.log Y ≤ g ^ (9 * w591178 + 61) := by
    have hgl : Real.log g ≤ g := Real.log_le_self hg0
    have w795911 : 0 ≤ Real.log g := Real.log_nonneg hg1
    have hn := hgn (9 * w591178 + 59)
    calc Real.log Y ≤ Real.log (g ^ (9 * w591178 + 59) * Z) := Real.log_le_log (by linarith) w099323
      _ = ((9 * w591178 + 59 : ℕ) : ℝ) * Real.log g + Real.log Z := by
          rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
      _ ≤ g ^ (9 * w591178 + 59) * g + g := by
          gcongr
      _ ≤ g ^ (9 * w591178 + 61) := by
          have e1 : g ^ (9 * w591178 + 61) = g ^ (9 * w591178 + 59) * g * g := by ring
          have u1 : g ≤ g ^ (9 * w591178 + 59) * g := le_mul_of_one_le_left hg0 (w097165 _)
          have w780697 := mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ g) (by linarith : 0 ≤ g ^ (9 * w591178 + 59) * g)
          linarith
  have w692140 : 0 ≤ Real.log Y := Real.log_nonneg w722820
  have hD : 100 * w809109 ^ 3 * (22 * w452652 + 56) * Real.log Y ^ 2 ≤ g ^ (21 * w591178 + 131) := by
    have a1 : w809109 ^ 3 ≤ g ^ 3 := pow_le_pow_left₀ w628739 w494436 3
    have a2 : 22 * w452652 + 56 ≤ 78 * g ^ (3 * w591178 + 4) := by linarith
    have a3 : Real.log Y ^ 2 ≤ (g ^ (9 * w591178 + 61)) ^ 2 := pow_le_pow_left₀ w692140 w146394 2
    calc 100 * w809109 ^ 3 * (22 * w452652 + 56) * Real.log Y ^ 2
        ≤ g * g ^ 3 * (78 * g ^ (3 * w591178 + 4)) * (g ^ (9 * w591178 + 61)) ^ 2 := by
          gcongr
          all_goals ((repeat' first | positivity | apply mul_nonneg | apply add_nonneg | apply pow_nonneg) <;> linarith)
      _ = 78 * g ^ (21 * w591178 + 130) := by ring
      _ ≤ g * g ^ (21 * w591178 + 130) :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hg0 _)
      _ = g ^ (21 * w591178 + 131) := by ring
  have hc0 : c ≠ 0 := by
    intro h; rw [h] at hc
    have : 0 < 1000 * (w591178 + 2) * (k + 2) * (c₁ + 2) := by positivity
    omega
  have w309609 : 1 ≤ M0 := by omega
  have w354342 : (M0 + 1) * (21 * w591178 + 132) ≤ c := by
    have e : 1000 * (w591178 + 2) * (k + 2) * (c₁ + 2) = 1000 * (w591178 + 2) * M0 := by rw [w646646]; ring
    rw [e] at hc
    exact w988879 w309609 hc
  have hfin : g ^ (21 * w591178 + 132) ≤ β := by
    have h : (g ^ (21 * w591178 + 132)) ^ c ≤ β ^ c := by
      calc (g ^ (21 * w591178 + 132)) ^ c
          = (T ^ c) ^ (M0 * (21 * w591178 + 132)) * (R ^ c) ^ (21 * w591178 + 132) := by rw [hg]; ring
        _ ≤ β ^ (M0 * (21 * w591178 + 132)) * β ^ (21 * w591178 + 132) := by
          gcongr
        _ = β ^ ((M0 + 1) * (21 * w591178 + 132)) := by ring
        _ ≤ β ^ c := pow_le_pow_right₀ w195375 w354342
    exact (pow_le_pow_iff_left₀ (by positivity) w814361 hc0).1 h
  have h4 : 4 * g ^ (21 * w591178 + 131) ≤ g ^ (21 * w591178 + 132) := by
    have e : g ^ (21 * w591178 + 132) = g ^ (21 * w591178 + 131) * g := pow_succ _ _
    have := mul_le_mul_of_nonneg_left (by linarith : (4:ℝ) ≤ g) (pow_nonneg hg0 (21 * w591178 + 131))
    linarith
  have w205049 : β ≤ N * β := le_mul_of_one_le_left w814361 hN1
  linarith

end w883580.Field.v690086.w451492
