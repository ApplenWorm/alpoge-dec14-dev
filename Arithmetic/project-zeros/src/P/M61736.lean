module
public import P.M14601
public import P.M14197
public import P.M90663

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

theorem w791049 {ω : v052466} {S ζ : ℝ} {n Y N' : ℕ} [NeZero (Y * N')] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hS : 1 ≤ S) (w246507 : S ^ 5 ≤ (Y : ℝ)) (w223238 : ω.v820467 Y ζ) (hζ : ζ ≤ 1)
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ ((Y * N' : ℕ) : ℝ)) :
    w428852 ω S n (w545922 Y N') (Y * N') Y := by
  have w597482 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have w594193 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hS0 : (0 : ℝ) < S := by linarith
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨X, hX, hXe⟩ := w800425 hY hN (N' := N')
    exact ⟨X, hX, by simp [w545922, hXe]⟩
  · obtain ⟨g, hg₁, hg₂⟩ := w610700 hY hN (N' := N')
    exact ⟨g, by simpa [w545922] using hg₁, by simpa [w545922] using hg₂⟩
  · intro P hP
    obtain ⟨w498202, w768970⟩ := w223238 P hP
    have hP2 : (P : ℝ) ≤ 2 * Y := by nlinarith
    have w094430 : 0 < (P : ℕ) := P.2.pos
    refine ⟨?_, ?_⟩
    · intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    ·
      have w773064 : ((P : ℕ) : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) hP2 n
      have w194575 : (1 : ℝ) ≤ 2 * Y := by linarith
      have w419551 : ((Y * N' : ℕ) : ℝ) = (Y : ℝ) * N' := by push_cast; ring
      have hN' : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N' := w419551 ▸ hq
      have w128625 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
      have w036682 : (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 ≤ (Y : ℝ) * N' := by rw [← pow_add]; exact hN'
      have hmN : (P : ℕ) ^ n ≤ N' := by
        have h1 : (2 * (Y : ℝ)) ^ n * (Y : ℝ) ≤ (2 * (Y : ℝ)) ^ n * (2 * (Y : ℝ)) ^ 6 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (Y : ℝ) ≤ 2 * Y := by linarith
            _ = (2 * (Y : ℝ)) ^ 1 := (pow_one _).symm
            _ ≤ (2 * (Y : ℝ)) ^ 6 := pow_le_pow_right₀ w194575 (by norm_num)
        have h2 : (2 * (Y : ℝ)) ^ n ≤ N' := by
          have := h1.trans w036682
          nlinarith
        exact_mod_cast w773064.trans h2
      obtain ⟨E₁, E₂, hU, hI, he₁, he₂⟩ := w345683 (m := (P : ℕ) ^ n) hY hN
        (Nat.one_le_pow _ _ w094430) hmN (N' := N')
      have w032394 : 2 * (((P : ℕ) ^ n : ℕ) : ℝ) / N' ≤ v918804 S := by
        have w384043 : S ^ 20 ≤ (Y : ℝ) ^ 5 := by
          calc S ^ 20 ≤ S ^ 25 := pow_le_pow_right₀ hS (by norm_num)
            _ = (S ^ 5) ^ 5 := by ring
            _ ≤ (Y : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) w246507 5
        have hA : 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 ≤ N' := by
          have w008945 : (2 * (Y : ℝ)) ^ 6 = 64 * Y ^ 6 := by ring
          rw [w008945] at w036682
          nlinarith [pow_pos w597482 5, pow_pos (show (0:ℝ) < 2 * Y by linarith) n]
        rw [v918804, div_le_iff₀ w128625]
        push_cast
        rw [inv_pow]
        calc 2 * ((P : ℕ) : ℝ) ^ n ≤ 2 * (2 * (Y : ℝ)) ^ n := by linarith
          _ ≤ (S ^ 20)⁻¹ * N' := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
            calc 2 * (2 * (Y : ℝ)) ^ n * S ^ 20 ≤ 2 * (2 * (Y : ℝ)) ^ n * (Y : ℝ) ^ 5 :=
                  mul_le_mul_of_nonneg_left w384043 (by positivity)
              _ ≤ N' := hA
      refine ⟨![E₁, E₂], ⟨w120375.2 hU, ?_⟩, by simpa [w545922] using hI⟩
      intro α
      fin_cases α
      · simpa [w545922] using he₁.trans (by exact_mod_cast w032394)
      · simpa [w545922] using he₂.trans (by exact_mod_cast w032394)

end w883580
