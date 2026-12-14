module
public import P.M72616
public import P.M50171
public import P.M71891
public import P.M34694

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v645675
variable [w439130.w181769.v080436]
open w903466
theorem _root_.w439130.w181769.w194994 (C₁ : ℝ)
    [w439130.w181769.w488775 (C₁ : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * (w439130.w181769.v594492 s)⌋₊ := by
  filter_upwards [w439130.w181769.w659038,
    w439130.w181769.w163605 C₁ (w439130.w181769.w293353 C₁),
    w439130.w181769.w163605 1 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w028810 1 (w439130.w181769.w056155 (by norm_num))] with s w946225 hC w513829 ht
  have hN : 4 * (w439130.w181769.v594492 s) ≤ ⌊5 * (w439130.w181769.v594492 s)⌋₊ := by linarith [Nat.lt_floor_add_one (5 * (w439130.w181769.v594492 s))]
  have w755921 : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ ≤ Real.exp ((w439130.w181769.v594492 s) + (w439130.w181769.v594492 s)) := by
        have e := (Real.log_le_iff_le_exp (by linarith)).1 w946225
        rw [Real.exp_add]
        exact mul_le_mul e e (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (⌊5 * (w439130.w181769.v594492 s)⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
theorem _root_.w439130.w181769.w933005 {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in w439130.w181769.v620471, 5 ≤ ⌈(w439130.w181769.v594492 s) ^ κ⌉₊ ∧ (w439130.w181769.v594492 s) ^ κ ≤ ⌈(w439130.w181769.v594492 s) ^ κ⌉₊ ∧
    (⌈(w439130.w181769.v594492 s) ^ κ⌉₊ : ℝ) ≤ 2 * (w439130.w181769.v594492 s) ^ κ := by
  filter_upwards [w439130.w181769.w028810 5 (w439130.w181769.w056155 (by norm_num))] with s ht
  have h : 5 ≤ (w439130.w181769.v594492 s) ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ (w439130.w181769.v594492 s) ^ κ by linarith)]⟩
def _root_.w439130.w181769.v670591 (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  (w439130.w181769.w485201 s) (κ + 5) + r * ((w439130.w181769.w485201 s) (κ + 6) + 2 * (w439130.w181769.v066965 s) * √(v489123 (w439130.w181769.v066965 s)) / k + (w439130.w181769.w485201 s) (κ + 5))
theorem _root_.w439130.w181769.w420325 {n : ℕ} (hn : 0 < n) (κ : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ k r : ℝ, 0 < k → k ≤ 2 * (w439130.w181769.v594492 s) ^ κ →
    r ≤ 5 * (w439130.w181769.v594492 s) → k * (w439130.w181769.v670591 s κ k r + (w439130.w181769.w485201 s) (κ + 6)) ≤ √(v489123 (w439130.w181769.v066965 s)) / (16 * √n * √(w439130.w181769.v594492 s)) := by
  filter_upwards [w439130.w181769.w484879,
    w439130.w181769.w028810 ((928 * √n) ^ 2) (w439130.w181769.w519269 n),
    w439130.w181769.w028810 1 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk w666504 hr
  have ht₀ : 0 < (w439130.w181769.v594492 s) := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : (w439130.w181769.v594492 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * (w439130.w181769.w485201 s) (κ + 5) ≤ 2 * (w439130.w181769.v594492 s)⁻¹ ^ 5 :=
    calc k * (w439130.w181769.w485201 s) (κ + 5) ≤ 2 * (w439130.w181769.v594492 s) ^ κ * (w439130.w181769.w485201 s) (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * ((w439130.w181769.v594492 s) * (w439130.w181769.v594492 s)⁻¹) ^ κ * (w439130.w181769.v594492 s)⁻¹ ^ 5 := by rw [w439130.w181769.w485201]; ring
      _ = 2 * (w439130.w181769.v594492 s)⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow, mul_one]
  have h₆ : k * (w439130.w181769.w485201 s) (κ + 6) ≤ 2 * (w439130.w181769.v594492 s)⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * (w439130.w181769.w485201 s) (κ + 6) + 2 * (w439130.w181769.v594492 s)⁻¹ ^ 2 * √(v489123 (w439130.w181769.v066965 s)) + k * (w439130.w181769.w485201 s) (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : (w439130.w181769.v594492 s)⁻¹ ^ 4 ≤ (w439130.w181769.v594492 s)⁻¹ * (2 * √(v489123 (w439130.w181769.v066965 s))) :=
    calc (w439130.w181769.v594492 s)⁻¹ ^ 4 ≤ (w439130.w181769.v594492 s)⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : (w439130.w181769.v594492 s)⁻¹ ^ 5 ≤ (w439130.w181769.v594492 s)⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (w439130.w181769.v670591 s κ k r + (w439130.w181769.w485201 s) (κ + 6)) = k * (w439130.w181769.w485201 s) (κ + 5) + k * (w439130.w181769.w485201 s) (κ + 6) +
        r * (k * (w439130.w181769.w485201 s) (κ + 6) + 2 * (w439130.w181769.v594492 s)⁻¹ ^ 2 * √(v489123 (w439130.w181769.v066965 s)) + k * (w439130.w181769.w485201 s) (κ + 5)) := by
        rw [w439130.w181769.v670591, show (w439130.w181769.v066965 s) = (w439130.w181769.v594492 s)⁻¹ ^ 2 from rfl]
        generalize (w439130.w181769.v594492 s)⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * (w439130.w181769.v594492 s)⁻¹ ^ 5 + 2 * (w439130.w181769.v594492 s)⁻¹ ^ 5 + 5 * (w439130.w181769.v594492 s) * (2 * (w439130.w181769.v594492 s)⁻¹ ^ 5 + 2 * (w439130.w181769.v594492 s)⁻¹ ^ 2 * √(v489123 (w439130.w181769.v066965 s)) + 2 * (w439130.w181769.v594492 s)⁻¹ ^ 5) := by
        gcongr
    _ = 4 * (w439130.w181769.v594492 s)⁻¹ ^ 5 + 20 * (w439130.w181769.v594492 s)⁻¹ ^ 4 + 10 * ((w439130.w181769.v594492 s)⁻¹ * √(v489123 (w439130.w181769.v066965 s))) := by field_simp; ring
    _ ≤ 58 * ((w439130.w181769.v594492 s)⁻¹ * √(v489123 (w439130.w181769.v066965 s))) := by linarith
    _ = √(v489123 (w439130.w181769.v066965 s)) / (16 * √n * √(w439130.w181769.v594492 s)) * (928 * √n / √(w439130.w181769.v594492 s)) := by
        rw [div_mul_div_comm, mul_assoc _ √(w439130.w181769.v594492 s), Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
theorem _root_.w439130.w181769.w209968 (a : ℕ) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ k r : ℝ, (w439130.w181769.v594492 s) ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * (w439130.w181769.v594492 s) →
    r * (1 / k) ≤ 1 / 2 ∧ w439130.w181769.v670591 s (a + 3) k r + r * (1 / k) * √(v489123 (w439130.w181769.v066965 s)) ≤ (w439130.w181769.w485201 s) a := by
  filter_upwards [w439130.w181769.w484879,
    w439130.w181769.w028810 4 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811,
    w439130.w181769.w739528 26 0 (a + 2) (w439130.w181769.w056155 (by norm_num))]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ w492433 k r hk hr₀ hr
  have ht₀ : 0 < (w439130.w181769.v594492 s) := by linarith
  have hu : (w439130.w181769.v594492 s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ (w439130.w181769.w485201 s) (a + 3) := by rw [w439130.w181769.w485201, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have w573381 := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * (w439130.w181769.v594492 s) * (w439130.w181769.w485201 s) 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / (w439130.w181769.v594492 s) ^ 2 := by rw [w439130.w181769.w485201]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → (w439130.w181769.w485201 s) b ≤ (w439130.w181769.v594492 s)⁻¹ * (w439130.w181769.w485201 s) (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : (w439130.w181769.v066965 s) ≤ 1 := pow_le_one₀ (show 0 ≤ (w439130.w181769.v594492 s)⁻¹ by positivity) hu
    have h₁ : 2 * (w439130.w181769.v066965 s) * √(v489123 (w439130.w181769.v066965 s)) / k ≤ 2 * 1 * (w439130.w181769.v594492 s)⁻¹ * (w439130.w181769.w485201 s) (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at w492433
    calc w439130.w181769.v670591 s (a + 3) k r + r * (1 / k) * √(v489123 (w439130.w181769.v066965 s)) ≤ (w439130.w181769.w485201 s) (a + 3) + 5 * (w439130.w181769.v594492 s) * ((w439130.w181769.v594492 s)⁻¹ * (w439130.w181769.w485201 s) (a + 3) +
          2 * 1 * (w439130.w181769.v594492 s)⁻¹ * (w439130.w181769.w485201 s) (a + 3) + (w439130.w181769.v594492 s)⁻¹ * (w439130.w181769.w485201 s) (a + 3)) + 5 * (w439130.w181769.v594492 s) * (w439130.w181769.w485201 s) (a + 3) * (w439130.w181769.v594492 s)⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold w439130.w181769.v670591
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * (w439130.w181769.w485201 s) (a + 3) := by field_simp; ring
      _ ≤ (w439130.w181769.w485201 s) a := w492433.trans (anti (by omega))
theorem _root_.w439130.w181769.w506771 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] [w439130.w181769.w488775 (C₁ : ℝ)] (w297025 : c + c' + 6 ≤ w439130.w181769.v080436.be) : ∃ M : ℕ, M = c + c' + 4 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471,
    s.lam ^ c + s.lam ^ c' + (w439130.w181769.v739766 s) * (n * (s.w637976 n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * (w439130.w181769.v594492 s) →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ (w439130.w181769.v739766 s) * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2) := by
  refine ⟨c + c' + 1 + 2 + 1, by omega, ?_⟩
  filter_upwards [w439130.w181769.w607795,
    w439130.w181769.w537993 n (C₀ := C₀) (by omega),
    w439130.w181769.w861565 (n * ((n + 4) * C₀ + 22)) 1 (w439130.w181769.w015482 n C₀) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w861565 6 1 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w687751 (4 * n * C₁) 1 (w439130.w181769.w057071 n C₁) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w687751 1 (c + c' + 1 + 2 + 1 + 1) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w580555,
    w439130.w181769.w163605 4 (w439130.w181769.w056155 (by norm_num))]
    with s ⟨σ₀, σ⟩ ⟨w826227, hΔ, _⟩ hn w911673 hC hM ⟨ht, w326185, _⟩ w513829
  clear w297025
  have hl : 2 ≤ s.lam := ht.trans w326185
  rw [pow_one] at hn w911673 hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.w637976 n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : (w439130.w181769.v739766 s) * (n * (s.w637976 n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [v106699 hl c c', v106699 hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : (w439130.w181769.v739766 s) * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end w357961.w080701.v645675
