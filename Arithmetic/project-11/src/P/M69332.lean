import P.M23956
import P.M65090

namespace w403962

def w847092 (M n : ℕ) : ℕ := max (max n 10) M

def w037674 (M n : ℕ) : ℕ := 17 * 1755 ^ n + w847092 M n + 5

def w923378 (n : ℕ) : ℕ := 1729 * 2 ^ n

def w206931 (M n : ℕ) : ℕ :=
  max (w037674 M n * w923378 n) (10 * ((n + 4) * 10 + 21))

def w785265 (M n : ℕ) : ℕ :=
  w206931 M n + 10 * (w037674 M n + 30) +
    w037674 M n * w923378 n

def w100690 (M n : ℕ) : ℕ :=
  w785265 M n ^ 2 + 10 ^ 6 * (w847092 M n + 1) ^ 3 + w206931 M n +
    11 * n + 20 + 10 ^ 30

def w779752 (M n : ℕ) : ℕ := 3 ^ w100690 M n

theorem w725102 (M n : ℕ) (J : ℝ) (w513829 : (w779752 M n : ℝ) ≤ J) :
    w654617 ≤ Real.log J ∧ 10 ^ 6 * ((w847092 M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧
    Real.log J ^ (w037674 M n * w923378 n) ≤ J ∧
    ∀ c₀ : ℝ, c₀ ≤ M →
      w799988 n (w037674 M n) (w206931 M n) c₀ J (Real.log J) := by
  set t := Real.log J
  have w061976 : (3 : ℝ) ^ w100690 M n ≤ J := by
    rw [w779752, Nat.cast_pow, Nat.cast_ofNat] at w513829
    exact w513829
  have hJ₀ : 0 < J := lt_of_lt_of_le (by positivity) w061976
  have hR : (w100690 M n : ℝ) ≤ t := by
    have h := Real.log_le_log (by positivity) w061976
    rw [Real.log_pow] at h
    nlinarith [w755538, (w100690 M n).cast_nonneg (α := ℝ)]
  simp only [w100690, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] at hR
  have hn := n.cast_nonneg (α := ℝ)
  have hC := (w206931 M n).cast_nonneg (α := ℝ)
  have hK : (0 : ℝ) ≤ (w785265 M n : ℝ) ^ 2 := by positivity
  have hm : (w847092 M n : ℝ) + 1 ≤ (w847092 M n + 1) ^ 3 :=
    le_self_pow₀ (by linarith [(w847092 M n).cast_nonneg (α := ℝ)]) (by norm_num)
  have ht : (10 : ℝ) ^ 30 ≤ t := by linarith
  have w462571 : ∀ a ≤ w785265 M n, t ^ a ≤ J := fun a ha =>
    (pow_le_pow_right₀ (by linarith) ha).trans <|
      (w237565 t _ (by linarith)).trans_eq (Real.exp_log hJ₀)
  have hsum : w785265 M n = w206931 M n +
      10 * (w037674 M n + 30) + w037674 M n * w923378 n := rfl
  refine ⟨ht, by linarith, w462571 _ (by omega), fun c₀ hc₀ => ?_⟩
  have w482046 : (20 : ℝ) ≤ J := by
    have h := Real.add_one_le_exp t
    rw [Real.exp_log hJ₀] at h
    linarith
  have hb : 20 ≤ w037674 M n := by
    have : 10 ≤ w847092 M n := le_trans (le_max_right n 10) (le_max_left _ _)
    have : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    unfold w037674
    omega
  have hM : (M : ℝ) ≤ w847092 M n := by exact_mod_cast le_max_right _ _
  have ht₂ : t ≤ t ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  exact ⟨le_rfl, w482046, hb, ⟨by linarith, by linarith, by linarith⟩, w462571 _ (by omega),
    w462571 _ (by omega)⟩

end w403962
