import P.M43338

namespace w439130.D

theorem w807799 (c1 w915672 w383179 : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) ∧
    Q ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) ∧
    (w915672 a N d + w383179 a N d) * (c1 a N d + 1) ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) ∧
    2 * (2 * v989661 a N + 1) * c1 a N d ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) := by
  unfold w316249
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * (J₀ + Q + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (w915672 a N d + w383179 a N d) * (c1 a N d + 1) ≤ (w915672 a N d + w383179 a N d + 1) * (c1 a N d + 1) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = (c1 a N d + 1) * (w915672 a N d + w383179 a N d + 1) * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * v989661 a N + 1) * c1 a N d ≤ (c1 a N d + 1) * (4 * v989661 a N + 4) := by nlinarith
      _ = (c1 a N d + 1) * 1 * (4 * v989661 a N + 4) * 1 := by ring
      _ ≤ _ := by gcongr <;> omega

theorem w526197 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * w040448 a N d ∧ 1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * w040448 a N d := by
  unfold w040448 w117922
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hP : 100 * (a * N ^ 2) + 5 ≤ v989661 a N + 100 * a ^ 2 * N ^ 4 + 5 := by nlinarith
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have w388882 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (v989661 a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ d * (2 * (d + 1) * (v989661 a N + 100 * a ^ 2 * N ^ 4 + 5)) := Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (v989661 a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ hP
      _ ≤ 10 * max a d * (2 * (d + 1) * (v989661 a N + 100 * a ^ 2 * N ^ 4 + 5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem w526830 (c1 w915672 w383179 : ℕ → ℕ → ℕ → ℕ) : w807776 c1 w915672 w383179 := by
  intro a N d J₀ Q ha hN hd X h lx lE hX w619423 hlo w974735 w065503
  obtain ⟨w456038, w475049, w303567, w824431, w353047, w629055⟩ := w807799 c1 w915672 w383179 a N d J₀ Q
  obtain ⟨s1, s2⟩ := w526197 ha hN hd
  have w966046 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ w316249 c1 w915672 w383179 a N d * (J₀ + Q + 1) → (u : ℝ) * X < h := fun u hu =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) w966046) w619423
  have e1 := below _ w456038
  have e2 := below _ w475049
  have w694113 := below _ w303567
  have w033666 := below _ w824431
  have w574061 := below _ w353047
  have w727708 := below _ w629055
  push_cast at e1 e2 w694113 w033666 w574061 w727708
  have w960052 : 10 * a ≤ 10 * max a d := by have := le_max_left a d; omega
  have w424745 : 10 * d ≤ 10 * max a d := by have := le_max_right a d; omega
  have w306636 : 0 < w040448 a N d := by unfold w040448 w117922; positivity
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ (d : ℝ) * (w040448 a N d : ℝ) := by exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤ ((10 * max a d : ℕ) : ℝ) * (w040448 a N d : ℝ) := by
    exact_mod_cast s2
  have w855929 : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast w960052
  have w462578 : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast w424745
  have w425014 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have w293067 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w532320 : (0 : ℝ) < (w040448 a N d : ℝ) := by exact_mod_cast w306636
  have hn1 : ((v989661 a N + 1 : ℕ) : ℝ) = (v989661 a N : ℝ) + 1 := by push_cast; ring
  rw [hn1]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (w040448 a N d : ℝ)
  set n : ℝ := (v989661 a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have w143865 : 0 ≤ n := Nat.cast_nonneg _
  have w021170 : 0 ≤ c * X := mul_nonneg hc0 w966046
  have w562137 : c * X + X < h := by linarith
  have w767044 : 0 < h := by linarith
  have w453034 : 10 ≤ m := by linarith
  have w513829 : 0 < m * h := mul_pos (by linarith) w767044
  have w371883 : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right w453034 w767044.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨w513829, ?_, ?_, ?_, div_nonneg (by linarith) w513829.le, div_mul_cancel₀ _ w513829.ne', ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · linarith
  · linarith
  · rw [div_le_iff₀ w513829]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ w513829]
    have := mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a)
    have := mul_le_mul_of_nonneg_right w855929 w767044.le
    linarith
  · have := mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d)
    have := mul_le_mul_of_nonneg_right w462578 w767044.le
    linarith
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx := mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h := mul_le_mul_of_nonneg_left w727708.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have w362322 : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ w532320 w513829]
      have := mul_le_mul_of_nonneg_right key w532320.le
      have := mul_le_mul_of_nonneg_right r1 w767044.le
      linarith
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((w915672 a N d : ℝ) + w383179 a N d) * (1 + c * X) ≤ ((w915672 a N d : ℝ) + w383179 a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤ (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    have w207706 := mul_le_mul_of_nonneg_right r2 w767044.le
    linarith

end w439130.D
