import P.M20832

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w093005 w885182 w451514)

namespace w819522

variable {F : Type} [Field F] [NumberField F]

theorem w661882 (hH : w291650) : w370835 (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : w168457 (0 : 𝓞 F) = 0 := by simp [w439130.v896959.w168457, NumberField.house]
  linarith

theorem w536749 (hH : w291650) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    w370835 (M * ∏ i ∈ Finset.range t, f i) ≤ w370835 M + ∑ i ∈ Finset.range t, w370835 (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end w819522

open w819522 in
theorem w233035 : w816906 := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M w513829 hz hg hM w354958
  have w532320 : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast w532320
  have w306636 : (0 : ℝ) < k := by linarith
  have w895601 : (k : ℝ) ≠ 0 := ne_of_gt w306636
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr w306636
  have hL : ∀ j, 0 ≤ w370835 (z (u j)) ∧ w370835 (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have w713276 : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, w661882 hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : w744622 s z u M ≠ 0 := by
    unfold w744622
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact w713276 j j.isLt
  have w890153 : ((w885182 k : ℕ) : ℝ) = 4 * k := by simp [w885182]
  have w121855 : ((w093005 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [w093005]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨w163131, w528902, hγ'⟩ := hg j hj
    have w813352 : (0 : ℝ) < 4 * k := by linarith
    have e1 : w451514 k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [w451514, w890153]
    refine ⟨?_, w713276 j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans w163131 (le_trans (Nat.le_self_pow (by norm_num) k) (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold w744622
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i)) (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [w890153]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) w813352.le
    · have e2 : (g j : ℝ) * (w370835 (z (u j)) / ((w885182 k : ℕ) * J)) = (g j * (w370835 (z (u j)) / J)) / (4 * k) := by
        rw [w890153]; field_simp
      rw [e1, e2, w121855]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) = (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have w053627 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have w740289 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have w157548 : (γ j + 1 / k) / (4 * k) ≤ (g j * (w370835 (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have w065034 : w370835 (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ w513829]; linarith [(hL j).2]
      have w678697 : 0 ≤ w370835 (z (u j)) / J := div_nonneg (hL j).1 w513829.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast w163131
      have := mul_le_mul hgk w065034 w678697 (by linarith)
      nlinarith
  · have w482950 : w370835 (w744622 s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold w744622
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (w536749 hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, w370835 (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [w121855, w890153]
    have w181692 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right w181692 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end w439130.w906888.w735106
