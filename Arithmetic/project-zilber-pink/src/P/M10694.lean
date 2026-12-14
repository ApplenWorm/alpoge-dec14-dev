module
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580

theorem w919494 (c c' a : ℕ) (hac : c + 3 ≤ a) (w910096 : c' + 1 ≤ a) {u T : ℝ}
    (hu : 200 ≤ u) (hT : 2 * u ≤ T) {q₀ : ℕ} (hq₁ : u ^ a < q₀) (hq₂ : (q₀ : ℝ) ≤ 2 * u ^ a) :
    ∃ (η : ℝ) (L K : ℕ), 0 < η ∧ η ≤ 1 / 50 ∧ η ≤ (u ^ c')⁻¹ ∧ η ≤ u⁻¹ ∧
      Real.exp (L * η) ≤ q₀ * (1 - 1 / T) ∧ Real.log q₀ ≤ L * η + 3 / u ∧
      u ^ c' ≤ Real.exp (L * η) ∧ 2 ≤ Real.exp (L * η) ∧ K ≤ 2 * L ∧
      4 * u ^ (c + 2) * Real.exp (L * η) ≤ Real.exp (K * η) ∧
      Real.exp (K * η) ≤ u ^ (a + c + 3) ∧ (K : ℝ) ≤ u ^ (a + c' + 2) := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have w589757 : ∀ n : ℕ, 1 ≤ u ^ n := fun n => one_le_pow₀ hu1
  have w075072 : ∀ n : ℕ, 0 < u ^ n := fun n => pow_pos hu0 n
  have w235109 : u ≠ 0 := hu0.ne'
  have w404670 : 0 < T := by linarith
  set η : ℝ := (50 * u ^ (c' + 1))⁻¹ with hη
  have hP1 : u ^ c' ≤ u ^ (c' + 1) := pow_le_pow_right₀ hu1 (Nat.le_succ c')
  have hP2 : u ≤ u ^ (c' + 1) := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (c' + 1) := pow_le_pow_right₀ hu1 (by omega)
  have w458178 : 0 < η := by rw [hη]; exact inv_pos.2 (by linarith [w075072 (c' + 1)])
  have w103363 : η ≤ 1 / 50 := by
    rw [hη, show (1 : ℝ) / 50 = (50 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [w589757 (c' + 1)])
  have w886686 : η ≤ (u ^ c')⁻¹ := by
    rw [hη]; exact inv_anti₀ (w075072 c') (by linarith [w075072 (c' + 1)])
  have w052094 : η ≤ u⁻¹ := by
    rw [hη]; exact inv_anti₀ hu0 (by linarith [w075072 (c' + 1)])
  set s : ℝ := 1 - 1 / T with hs
  have w836543 : 1 / T ≤ 1 / (2 * u) := one_div_le_one_div_of_le (by linarith) hT
  have w510653 : 0 < 1 / T := one_div_pos.2 w404670
  have w344415 : 1 / 2 ≤ s := by
    have : 1 / (2 * u) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [hs]; linarith
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have w190203 : (0 : ℝ) < q₀ := lt_trans (w075072 a) hq₁
  have hua : u ≤ u ^ a := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ a := pow_le_pow_right₀ hu1 (by omega)
  have hqs : u ^ a / 2 ≤ q₀ * s := by
    have := mul_le_mul_of_nonneg_left w344415 w190203.le
    linarith
  have w519096 : 0 < q₀ * s := mul_pos w190203 hs0
  set v : ℝ := Real.log (q₀ * s) with w573381
  have w961853 : 0 ≤ v := Real.log_nonneg (by linarith)
  have w875843 : Real.exp v = q₀ * s := Real.exp_log w519096
  set L : ℕ := ⌊v / η⌋₊ with hL
  have w831488 : (L : ℝ) * η ≤ v := (le_div_iff₀ w458178).1 (Nat.floor_le (div_nonneg w961853 w458178.le))
  have hL2 : v < ((L : ℝ) + 1) * η := (div_lt_iff₀ w458178).1 (Nat.lt_floor_add_one _)
  have w482157 : v < (L : ℝ) * η + η := by rw [add_mul, one_mul] at hL2; exact hL2
  have hui : 0 < u⁻¹ := inv_pos.2 hu0
  set w : ℝ := Real.log (4 * u ^ (c + 2)) with hw
  have w361062 : 1 ≤ 4 * u ^ (c + 2) := by linarith [w589757 (c + 2)]
  have hw0 : 0 ≤ w := Real.log_nonneg w361062
  have w754988 : Real.exp w = 4 * u ^ (c + 2) := Real.exp_log (by linarith)
  set J : ℕ := ⌈w / η⌉₊ with w513829
  have hJ1 : w ≤ (J : ℝ) * η := (div_le_iff₀ w458178).1 (Nat.le_ceil _)
  have hJ2 : (J : ℝ) * η < w + η := by
    have := Nat.ceil_lt_add_one (div_nonneg hw0 w458178.le)
    rw [← w513829] at this
    have h := (mul_lt_mul_of_pos_right this w458178)
    rw [add_mul, div_mul_cancel₀ _ w458178.ne', one_mul] at h
    exact h
  set K : ℕ := L + J with hK
  have w491383 : (K : ℝ) * η = L * η + J * η := by rw [hK]; push_cast; ring
  have hwv : w + 2 * η ≤ v := by
    have w667311 : 2 * η ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have w376869 : 4 * u ^ (c + 2) * 2 ≤ q₀ * s := by
      have h3 : u ^ (c + 3) ≤ u ^ a := pow_le_pow_right₀ hu1 hac
      have h4 : u ^ (c + 3) = u ^ (c + 2) * u := pow_succ u (c + 2)
      nlinarith [w589757 (c + 2)]
    have w179243 : Real.log (4 * u ^ (c + 2) * 2) ≤ v := Real.log_le_log (by linarith [w075072 (c + 2)]) w376869
    rw [Real.log_mul (by linarith [w075072 (c + 2)] : (0 : ℝ) < 4 * u ^ (c + 2)).ne' (by norm_num)] at w179243
    rw [hw]; linarith
  have w451196 : J ≤ L := by
    have h1 : (J : ℝ) * η < (L : ℝ) * η := by linarith
    have h2 : (J : ℝ) < L := lt_of_mul_lt_mul_right h1 w458178.le
    exact_mod_cast h2.le
  have w931515 : -u⁻¹ ≤ Real.log s := by
    have hinv : s⁻¹ ≤ 1 + u⁻¹ := by
      have hr : u⁻¹ ≤ 1 / 200 := by
        rw [show (1 : ℝ) / 200 = (200 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) hu
      have hr0 : 0 < u⁻¹ := inv_pos.2 hu0
      have ht : 1 / T ≤ u⁻¹ / 2 := by
        have : 1 / (2 * u) = u⁻¹ / 2 := by field_simp
        linarith
      have hmul : 1 ≤ s * (1 + u⁻¹) := by
        have h_a := mul_le_mul_of_nonneg_right ht hui.le
        have w978127 := mul_le_mul_of_nonneg_left hr hui.le
        rw [hs]; linarith
      calc s⁻¹ ≤ s⁻¹ * (s * (1 + u⁻¹)) := le_mul_of_one_le_right (inv_nonneg.2 hs0.le) hmul
        _ = 1 + u⁻¹ := by field_simp
    have := Real.one_sub_inv_le_log_of_pos hs0
    linarith
  have w008990 : v = Real.log q₀ + Real.log s := Real.log_mul w190203.ne' hs0.ne'
  refine ⟨η, L, K, w458178, w103363, w886686, w052094, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · rw [← w875843]; exact Real.exp_le_exp.2 w831488
  · have : 3 / u = 3 * u⁻¹ := by ring
    rw [this]
    linarith
  ·
    have w800715 : u ^ a / 4 ≤ Real.exp (L * η) := by
      have h1 : Real.exp (v + -η) ≤ Real.exp (L * η) := Real.exp_le_exp.2 (by linarith)
      have h2 : 1 / 2 ≤ Real.exp (-η) := by have := Real.add_one_le_exp (-η); linarith
      rw [Real.exp_add, w875843] at h1
      linarith [mul_le_mul hqs h2 (by norm_num) w519096.le]
    have h3 : u ^ (c' + 1) ≤ u ^ a := pow_le_pow_right₀ hu1 w910096
    have h4 : u ^ (c' + 1) = u ^ c' * u := pow_succ u c'
    linarith [mul_le_mul_of_nonneg_left hu (w075072 c').le, w075072 c']
  · have w800715 : u ^ a / 4 ≤ Real.exp (L * η) := by
      have h1 : Real.exp (v + -η) ≤ Real.exp (L * η) := Real.exp_le_exp.2 (by linarith)
      have h2 : 1 / 2 ≤ Real.exp (-η) := by have := Real.add_one_le_exp (-η); linarith
      rw [Real.exp_add, w875843] at h1
      linarith [mul_le_mul hqs h2 (by norm_num) w519096.le]
    linarith [hua]
  · have h1 : Real.exp (L * η + w) ≤ Real.exp (K * η) := Real.exp_le_exp.2 (by rw [w491383]; linarith)
    rw [Real.exp_add, w754988] at h1
    linarith
  · have h1 : Real.exp (K * η) ≤ Real.exp (v + w + η) := Real.exp_le_exp.2 (by rw [w491383]; linarith)
    rw [Real.exp_add, Real.exp_add, w875843, w754988] at h1
    have he : Real.exp η ≤ 3 := by
      have := Real.exp_one_lt_d9
      have : Real.exp η ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      linarith
    have w230548 : (q₀ : ℝ) * s ≤ 2 * u ^ a := by
      have := mul_le_mul_of_nonneg_left hs1 w190203.le
      linarith
    have h2 : Real.exp (K * η) ≤ 2 * u ^ a * (4 * u ^ (c + 2)) * 3 := by
      calc Real.exp (K * η) ≤ q₀ * s * (4 * u ^ (c + 2)) * Real.exp η := h1
        _ ≤ 2 * u ^ a * (4 * u ^ (c + 2)) * 3 := by gcongr
    have h3 : u ^ (a + c + 3) = u ^ a * u ^ (c + 2) * u := by ring
    have h5 : 24 * (u ^ a * u ^ (c + 2)) ≤ u * (u ^ a * u ^ (c + 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_pos (w075072 a) (w075072 (c + 2))).le
    rw [h3]; linarith
  ·
    have w731177 : v ≤ 2 * u ^ a := by
      have : Real.log q₀ ≤ q₀ - 1 := Real.log_le_sub_one_of_pos w190203
      have : Real.log s ≤ 0 := Real.log_nonpos hs0.le hs1
      linarith
    have w218792 : (L : ℝ) ≤ 2 * u ^ a * (50 * u ^ (c' + 1)) := by
      have h1 : (L : ℝ) ≤ v / η := Nat.floor_le (div_nonneg w961853 w458178.le)
      rw [hη, div_inv_eq_mul] at h1
      linarith [mul_le_mul_of_nonneg_right w731177 (by linarith [w075072 (c' + 1)] : (0 : ℝ) ≤ 50 * u ^ (c' + 1))]
    have hK2 : (K : ℝ) ≤ 2 * L := by exact_mod_cast (show K ≤ 2 * L by omega)
    have h3 : u ^ (a + c' + 2) = u ^ a * u ^ (c' + 1) * u := by ring
    have h5 : 200 * (u ^ a * u ^ (c' + 1)) ≤ u * (u ^ a * u ^ (c' + 1)) :=
      mul_le_mul_of_nonneg_right hu (mul_pos (w075072 a) (w075072 (c' + 1))).le
    rw [h3]; linarith

end w883580
