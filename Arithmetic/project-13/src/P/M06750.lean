import P.M72764
import P.M23309
import P.M14770
import P.M04007
import P.M60705
import P.M38138
import P.M17587
import P.M35199
import P.M28137
import P.M56307
import P.M89925
import P.M05968
import P.M31552
import P.M79082
import P.M11191
import P.M04901
import P.M44652
import P.M93498
import P.M44118
import P.M14500
import P.M37527
import P.M43051
import P.M85888
import P.M11848
import P.M01568
import P.M91635
import P.M82907
import P.M79669
import P.M33352
import P.M80970
import P.M81211
import P.M81492
import P.M05060
import P.M40448
import P.M42316
import P.M14841
import P.M44363
import P.M19687
import P.M78325
import P.M15264
import P.M28769
import P.M33051
import P.M68042
import P.M29501
import P.M00409
import P.M65696
import P.M28530
import P.M98778
import P.M34170

namespace w439130.w949381.v686540
open w357961 w357961.w560388.w846893

section powers
variable {a k s : ℕ}

theorem w406357 (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 +
      (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) := by ring
  omega

theorem w623776 (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := w406357 k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem w389813 (hk : 1 ≤ k) (hs : s ≤ a) : w769371 k s s ≤
    ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) + (4 * a + 11)) := by
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * w164545 k) = 4 * (k : ℝ) ^ 4 := by unfold w164545; field_simp; ring
  have hc : w591178 k s 1 * w164545 k = 20 * (k : ℝ) ^ 2 * w864701 k s := by unfold w864701; field_simp
  have q := w406357 k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega)))
          (w623776 hk hs)
  unfold w769371
  rw [he, hc, w384700 k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end w439130.w949381.v686540
