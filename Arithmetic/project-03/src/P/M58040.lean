import P.M22208

namespace w439130.V.w121505.w575116
open w351061 (w719260)

private theorem w113725 (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

private theorem w688582 {N : ℕ+} {n S W : ℕ} (hN : (N : ℕ) ≤ 2 ^ n) (hS : S ≤ W) :
    (w630835 N S : ℕ) ≤ 2 ^ (W * (n + W * 2 ^ W)) := by
  have h1 : (2 ^ S).factorial ≤ 2 ^ (W * 2 ^ W) :=
    calc (2 ^ S).factorial ≤ (2 ^ S) ^ 2 ^ S := Nat.factorial_le_pow _
      _ = 2 ^ (S * 2 ^ S) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul hS (Nat.pow_le_pow_right two_pos hS))
  have h2 : (w630835 N S : ℕ) = (N * (2 ^ S).factorial) ^ S := by
    rw [w630835, PNat.pow_coe, PNat.mul_coe]
    rfl
  rw [h2, mul_comm W, pow_mul, pow_add]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul hN h1) _).trans (Nat.pow_le_pow_right (by positivity) hS)

private theorem w115411 {x n : ℕ} (hx : 0 < x) (h : x ≤ 2 ^ n) : Real.log x ≤ n := by
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  calc Real.log x ≤ Real.log (2 ^ n) := Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)
    _ = n * Real.log 2 := Real.log_pow _ _
    _ ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) h2

private theorem w935205 {n S S' W y : ℕ} (hn : n ≤ W) (hS : S ≤ W) (hS' : S' ≤ W) (hW : 1 ≤ W) (hy : 4 * W + 4 ≤ y) :
    2 * Real.log ((w630835 1 S ^ n * w630835 (w630835 1 S) S' : ℕ+) : ℕ) + (1 + 2 * Real.log (w630835 (w630835 1 S) S : ℕ)) ≤
      (2 ^ y : ℕ) := by
  have h1 := w688582 (N := 1) (n := 0) le_rfl hS
  have h2 := w688582 h1 hS
  have h3 := w688582 h1 hS'
  generalize w630835 (w630835 1 S) S' = N₃ at h3
  generalize w630835 (w630835 1 S) S = N₂ at h2
  generalize w630835 1 S = N₁ at h1
  have w573381 := w113725 W
  have hy' : (2 ^ W) ^ 4 * 16 ≤ 2 ^ y := by
    rw [← pow_mul, show 16 = 2 ^ 4 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  generalize 2 ^ W = v at h1 h2 h3 w573381 hy'
  have hv1 : 1 ≤ v := hW.trans w573381
  have e1 : W * (0 + W * v) ≤ v ^ 3 := by
    calc W * (0 + W * v) ≤ v * (0 + v * v) := by gcongr
      _ = v ^ 3 := by ring
  have e2 : W * (W * (0 + W * v) + W * v) ≤ 2 * v ^ 4 := by
    calc _ ≤ v * (v ^ 3 + v * v) := by gcongr
      _ = v ^ 4 + v ^ 3 := by ring
      _ ≤ _ := by have := Nat.pow_le_pow_right hv1 (show 3 ≤ 4 by norm_num); omega
  have h4 : ((N₁ ^ n * N₃ : ℕ+) : ℕ) ≤ 2 ^ (3 * v ^ 4) := by
    rw [PNat.mul_coe, PNat.pow_coe, show 3 * v ^ 4 = v ^ 3 * v + 2 * v ^ 4 by ring, pow_add, pow_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left (h1.trans (Nat.pow_le_pow_right two_pos e1)) _).trans
      (Nat.pow_le_pow_right (by positivity) (hn.trans w573381))) (h3.trans (Nat.pow_le_pow_right two_pos e2))
  have l1 := w115411 (N₁ ^ n * N₃).pos h4
  have w079641 := w115411 N₂.pos (h2.trans (Nat.pow_le_pow_right two_pos e2))
  have w166225 : 2 * (3 * v ^ 4) + (1 + 2 * (2 * v ^ 4)) ≤ 2 ^ y := by
    have := Nat.one_le_pow 4 v hv1
    omega
  generalize 3 * v ^ 4 = p at l1 w166225
  generalize 2 * v ^ 4 = p' at w079641 w166225
  generalize 2 ^ y = Y at w166225
  have w285968 : (2 * p + (1 + 2 * p') : ℝ) ≤ Y := by exact_mod_cast w166225
  linarith

private theorem w794082 (g : ℕ) : 4 * w353121 (g + 1) 4 ≤ w353121 g 5 := by
  have : w353121 (g + 1) 4 ≤ (2 * (1000 * (g + 1))) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  rw [mul_pow] at this
  rw [w441069 g 4, w353121, w353121] at *
  nlinarith [Nat.zero_le ((1000 * (g + 1)) ^ 4 * g)]

private theorem w991492 {g a : ℕ} (ha : a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g) : 4 * w353121 a 5 ≤ 2 ^ w353121 g 3 := by
  have h1 : ((g + 2) ^ (2 * g + 3)) ^ g ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (w113725 _) _) _
  have h2 : 1000 * (a + 1) ≤ 2 ^ ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) := by
    have w747348 := w113725 (g + 2)
    have w583709 : 1 ≤ 2 ^ ((g + 2) * (2 * g + 3) * g) := Nat.one_le_two_pow
    rw [pow_add, pow_add, ha]
    generalize ((g + 2) ^ (2 * g + 3)) ^ g = M at h1
    generalize 2 ^ ((g + 2) * (2 * g + 3) * g) = u at h1 w583709
    generalize 2 ^ (g + 2) = v at w747348
    nlinarith [Nat.mul_le_mul w583709 w747348, Nat.mul_le_mul h1 (show 1 ≤ v by omega)]
  have h3 : 2 + ((g + 2) * (2 * g + 3) * g + (g + 2) + 11) * 5 ≤ w353121 g 3 := by
    rw [w353121, mul_pow]
    nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos h3)
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 5)

private theorem v708517 {g q s c : ℕ} (h : q + s ≤ g) (hc : (g + 2) * (2 * g + 5) ≤ c) :
    (q + 1) * (s + s + size c * (g + 2) ^ (2 * g + 3)) ≤ size (c + 2) := by
  have h1 : (g + 2) ^ (2 * g + 5) ≤ size c :=
    (Nat.pow_le_pow_left (w113725 _) _).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right two_pos (hc.trans (w113725 c))))
  have h2 : size (c + 2) = size c ^ 4 := by rw [size, size, ← pow_mul, pow_add, show 2 ^ 2 = 4 by norm_num]
  have h3 : (g + 2) ^ (2 * g + 3) ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  have h4 : (g + 2) ^ 2 ≤ size c := (Nat.pow_le_pow_right (by omega) (by omega)).trans h1
  rw [h2]
  generalize (g + 2) ^ (2 * g + 3) = M at h3
  generalize size c = S at h3 h4
  have h5 : 2 * (g + 2) ≤ S := by nlinarith
  calc (q + 1) * (s + s + S * M) ≤ S * (S + S * S) := Nat.mul_le_mul (by omega) (by gcongr; omega)
    _ = S ^ 2 * (1 + S) := by ring
    _ ≤ S ^ 2 * S ^ 2 := Nat.mul_le_mul le_rfl (by nlinarith)
    _ = S ^ 4 := by ring

theorem w982922 {g j x : ℕ} (hx : j + 1 ≤ (g + 1) * 2 ^ x) :
    ∃ a L N, w626514 g j (2 ^ w353121 g 5 + x) (w719260 3 (w353121 g 3)) (w719260 4 (w353121 g 4)) a L N := by
  obtain ⟨a, ha⟩ : ∃ a, a = g + 1 + ((g + 2) ^ (2 * g + 3)) ^ g := ⟨_, rfl⟩
  have hga : g + 1 ≤ a := ha ▸ Nat.le_add_right _ _
  have hl := w991492 ha
  have c1 := w794082 g
  have c2 := w160689 (a := a) (show 0 < 5 by norm_num)
  have w915672 : w353121 (g + 1) 5 ≤ w353121 a 5 := w915304 5 hga
  have w905775 : w353121 (g + 1) 4 ≤ w353121 (g + 1) 5 := w220571 _ (by norm_num)
  have w383179 : w353121 (g + 1) 3 ≤ w353121 (g + 1) 4 := w220571 _ (by norm_num)
  have w550517 : w353121 (g + 1) 2 ≤ w353121 (g + 1) 3 := w220571 _ (by norm_num)
  have w548892 := w160689 (a := g + 1) (show 0 < 2 by norm_num)
  have w421463 : w353121 a 3 ≤ w353121 a 5 := w220571 _ (by norm_num)
  have w858088 : w353121 g 2 ≤ w353121 (g + 1) 2 := w915304 2 (Nat.le_succ g)
  have w564439 : 2 * w353121 g 3 ≤ w353121 g 4 := w415844 g 3
  have w670335 := w160689 (a := g) (show 0 < 3 by norm_num)
  have w903376 : (g + 2) * (2 * g + 5) ≤ w353121 g 2 := by
    rw [w353121, mul_pow]
    nlinarith [Nat.zero_le (g ^ 2)]
  have w823203 : ∀ c, w719260 3 c = size (2 ^ c) := fun _ => rfl
  have w748634 : ∀ c, w719260 4 c = 2 ^ size (2 ^ c) := fun _ => rfl
  have hβ : size (w353121 g 5) ≤ 2 ^ (2 ^ w353121 g 5 + x) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  have hsq : ∀ c, size (c + 1) = size c * size c := fun c => by rw [size, size, ← pow_add, pow_succ, mul_two]
  have w341115 : 2 ^ w353121 g 3 + 1 ≤ 2 ^ w353121 g 4 := Nat.pow_lt_pow_right one_lt_two (show w353121 g 3 < w353121 g 4 by omega)
  rw [w823203, w748634]
  generalize 2 ^ w353121 g 3 = p at hl w341115
  generalize 2 ^ w353121 g 4 = p' at w341115
  refine ⟨a, _, _, rfl, hga, rfl, w666759 (by omega), fun q s h => ?_, ?_, fun s n y hs hn hy => ?_, ?_, fun n hn => ?_⟩
  · exact (v708517 h w903376).trans ((w666759 (by omega)).trans hβ)
  · exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _)
  · have hM : g + 2 ≤ (g + 2) ^ (2 * g + 3) := Nat.le_self_pow (by omega) _
    generalize (g + 2) ^ (2 * g + 3) = M at ha hy hM
    have w747348 := (Nat.pow_le_pow_left hy n).trans (Nat.pow_le_pow_right (by omega) hn)
    have w583709 := (Nat.pow_le_pow_left (show s ≤ M by omega) n).trans (Nat.pow_le_pow_right (by omega) hn)
    omega
  · have w747348 : g + 1 ≤ size (g + 1 + w353121 (g + 1) 3) := (Nat.le_add_right _ _).trans (v986156 _)
    have w583709 : size (g + 1 + w353121 (g + 1) 3 + 1) ≤ size (w353121 g 5) := w666759 (by omega)
    rw [hsq] at w583709
    rw [pow_add]
    change _ ≤ size (w353121 g 5) * 2 ^ x
    generalize size (g + 1 + w353121 (g + 1) 3) = S at w747348 w583709
    calc (j + 1) * S ≤ S * 2 ^ x * S := Nat.mul_le_mul_right _ (hx.trans (Nat.mul_le_mul_right _ w747348))
      _ = S * S * 2 ^ x := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ w583709
  · have w747348 := v986156 p
    have w583709 : size (p + 1) ≤ size p' := w666759 w341115
    rw [hsq] at w583709
    exact w935205 (W := size p) (by omega) (w666759 (by omega)) (w666759 (by omega)) (by omega)
      (by nlinarith [show 5 ≤ size p by omega])

end w439130.V.w121505.w575116
