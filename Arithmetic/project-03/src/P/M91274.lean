module
public import P.M25128

@[expose] public section

namespace w439130.v447140

theorem w094423 : w709098 := by
  intro d t hd κ hκ _
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = 2 * w772693 d t := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = d + ν + 2 := ⟨_, rfl⟩
  have w935400 : (ν : ℝ) = 2 * (3 * (d : ℝ) + 4) * ((t : ℝ) + 1) := by
    rw [hν]; simp only [w772693]; push_cast; ring
  have h13 : 13 ≤ (3 * d + 4) * (t + 1) := by nlinarith [Nat.zero_le (d * t)]
  have w139661 : 26 ≤ ν := by rw [hν]; simp only [w772693]; omega
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_nonneg _
  have w344415 : Real.sqrt (2 * (d : ℝ)) ^ 2 = 2 * (d : ℝ) := Real.sq_sqrt (by positivity)
  have w361782 : Real.sqrt (2 * (d : ℝ)) ≤ 2 * d := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = ⌈Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1⌉₊ := ⟨_, rfl⟩
  have w400209 : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 ≤ E := by rw [hE]; exact Nat.le_ceil _
  have w238992 : (E : ℝ) < Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) + 1 + 1 :=
    by rw [hE]; exact Nat.ceil_lt_add_one (by positivity)
  have w303042 : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) + 1 / 2) ≤ 2 * d * ((ν : ℝ) + 1 / 2) :=
    mul_le_mul_of_nonneg_right w361782 (by positivity)
  have w052936 : E ≤ 2 * d * (ν + 1) + 2 := by
    have : (E : ℝ) ≤ ((2 * d * (ν + 1) + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have w427030 : 3 ≤ A := by omega
  have w057948 : d + 2 ≤ A := by omega
  have w129952 : 2 * d * (ν + 1) + 2 ≤ 2 * A ^ 2 := by rw [hA]; nlinarith
  have w485272 : A ^ 2 ≤ A ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w205781 : 3 * A ^ 3 ≤ A ^ 4 := by rw [pow_succ A 3, mul_comm 3]; exact Nat.mul_le_mul_left _ w427030
  have w203797 : A ^ 4 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w718474 : A ^ 5 ≤ A ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have w075212 : A ^ 3 + E ≤ A ^ 8 := by omega
  have hk : w117626 2 d t = (w298934 2 d t ^ 2 + 1) * (w581183 2 d t + A ^ 8 + 1) + 2 * w298934 2 d t ^ 2 + 7 := by
    subst hA; subst hν; rfl
  have w181692 : A ^ 8 + 1 ≤ w117626 2 d t := by
    have : w581183 2 d t + A ^ 8 + 1 ≤ (w298934 2 d t ^ 2 + 1) * (w581183 2 d t + A ^ 8 + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have w029414 : (w298934 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ w117626 2 d t := by
    have : (w298934 2 d t ^ 2 + 1) * (A ^ 3 + E) ≤ (w298934 2 d t ^ 2 + 1) * (w581183 2 d t + A ^ 8 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have w801071 : 2 * w298934 2 d t ^ 2 + 7 ≤ w117626 2 d t := by omega
  have w943216 : 8 * d * (d + 1) ≤ A ^ 3 := by
    have h1 : 8 * d * (d + 1) ≤ A * A * A :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    rw [pow_succ, pow_two]; exact h1
  have w113289 : 4 * (d + 2) ≤ A ^ 3 := by
    have : 4 * (d + 2) ≤ A * A := Nat.mul_le_mul (by omega) w057948
    rw [← pow_two] at this; omega
  have w687296 : d * (ν - 1) ≤ A ^ 3 := by
    have : d * (ν - 1) ≤ A * A := Nat.mul_le_mul (by omega) (by omega)
    rw [← pow_two] at this; omega
  have hr : w298934 2 d t = 2 * 2 * (d + 1) * (t + 1) := rfl
  have w367731 : 2 ≤ w298934 2 d t := by rw [hr]; nlinarith [Nat.zero_le (d * t)]
  have w532320 : (0 : ℝ) < (w117626 2 d t : ℝ) := by exact_mod_cast (show 0 < w117626 2 d t by omega)
  have w963490 : 4 * ((d : ℝ) + 2) / (w117626 2 d t : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show 4 * (d + 2) ≤ w117626 2 d t by omega)) w532320.le
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have w947932 : 6 * (d : ℝ) + 6 ≤ 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) := by
    have e1 : 1 / ((t : ℝ) + 1) * ((ν : ℝ) - 2) = 2 * (3 * (d : ℝ) + 4) - 2 / ((t : ℝ) + 1) := by
      rw [w935400]; field_simp <;> ring
    have e2 : 2 / ((t : ℝ) + 1) ≤ 2 := div_le_self (by norm_num) (by have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith)
    rw [e1]; linarith
  have w678936 : (0 : ℝ) ≤ (ν : ℝ) - 2 := by
    have : (26 : ℝ) ≤ ν := by exact_mod_cast w139661
    linarith
  have hκν : Real.sqrt (2 * (d : ℝ)) * ((ν : ℝ) - 2) ≤ κ * ((ν : ℝ) - 2) :=
    mul_le_mul_of_nonneg_right hκ w678936
  have w328243 : (E : ℝ) + 3 + 4 * ((d : ℝ) + 2) / (w117626 2 d t : ℝ) ≤
      (κ + 1 / ((t : ℝ) + 1)) * ((ν : ℝ) - 2) := by
    linarith
  have w795875 : 2 * (2 : ℝ) * ((d : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) * (w298934 2 d t : ℝ) := by
    have key : ∀ X : ℝ, X ≤ 1 / ((t : ℝ) + 1) * (X * ((t : ℝ) + 1)) := fun X => by
      rw [mul_comm X, ← mul_assoc, one_div_mul_cancel hT.ne', one_mul]
    have h4 := key (4 * ((d : ℝ) + 1))
    rw [hr]; push_cast; linarith
  refine ⟨1, E, ν, ?_, by omega, ?_, le_trans w943216 (by omega), w400209⟩
  swap
  · rw [← hA]; omega
  rw [← hA]
  unfold w526686
  refine ⟨le_rfl, by omega, by omega, by norm_num, by omega, by omega, by omega, by omega, w801071, w029414,
    le_trans w687296 (by omega),
    w367731, by positivity, ?_, ?_, ?_⟩
  · exact_mod_cast w795875
  · have : (0 : ℝ) < 1 / ((t : ℝ) + 1) := by positivity
    linarith
  · exact_mod_cast w328243

end w439130.v447140
