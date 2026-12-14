module
public import P.M45816
public import P.M50171
public import P.M90324
public import P.M07549

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
variable [w439130.w181769.v080436]
open w903466
theorem _root_.w439130.w181769.w123383 : ∀ᶠ s : Sc in w439130.w181769.v620471, v489123 (w439130.w181769.v066965 s) ≤ 1 / 100 ∧ (w999028 (w439130.w181769.v066965 s) s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [w439130.w181769.w028810 10 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w194841 0 (w439130.w181769.w056155 (by norm_num))] with s ht hl
  have h₀ : 0 ≤ (w439130.w181769.v066965 s) := sq_nonneg _
  have h₁ : (w439130.w181769.v066965 s) ≤ 1 / 100 :=
    calc (w439130.w181769.v066965 s) ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(w433810 h₀ (by linarith)).trans h₁, ?_⟩
  rw [w999028, Real.coe_toNNReal _ (by unfold v579514; positivity), v579514]
  nlinarith
theorem _root_.w439130.w181769.w785398 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ p : w353565 C₀ s.J,
    v234420 (w748927 (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.w253057 C₀)) s.J⁻¹ := by
  filter_upwards [w439130.w181769.w163605 2 (w439130.w181769.w056155 (by norm_num))] with s w513829 p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (w922450 h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.w253057 C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.w253057 C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.w253057 C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.w253057 C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.w253057 C₀ + 1 : ℕ) / (2 * s.J) + (s.w253057 C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast w446868 _ _ _ c) card
theorem _root_.w439130.w181769.w566135 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] (hm : k ≤ 2 * n + 51) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ k' ≤ k,
    100 * Real.log (s.v115716 n C₀ k') ≤ (w439130.w181769.v594492 s) ^ 3 := by
  filter_upwards [w439130.w181769.w537993 n (C₀ := C₀) (by omega),
    w439130.w181769.w028810 (100 * (k * ((n + 4) * C₀ + 21) + 2)) (w439130.w181769.w655402 n C₀ hm),
    w439130.w181769.w028810 1 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w163605 1 (w439130.w181769.w056155 (by norm_num))]
    with s ⟨_, hD, _⟩ ht h1 w513829 k' hk
  have base : (1 : ℝ) ≤ s.v929462 n C₀ := (one_le_pow₀ w513829).trans (Nat.le_ceil _)
  have w462571 : (1 : ℝ) ≤ (s.v929462 n C₀ : ℝ) ^ k := one_le_pow₀ base
  have w280941 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.v115716 n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * (w439130.w181769.v594492 s) :=
    calc Real.log (s.v115716 n C₀ k') ≤ Real.log (3 * (s.v929462 n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.v115716]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.w637976 n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.w637976]
      _ ≤ 2 * (w439130.w181769.v594492 s) + k * (((n + 4) * C₀ + 21) * (w439130.w181769.v594492 s)) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * (w439130.w181769.v594492 s) := by linarith
    _ ≤ (w439130.w181769.v594492 s) * (w439130.w181769.v594492 s) := by gcongr
    _ ≤ (w439130.w181769.v594492 s) ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
theorem _root_.w439130.w181769.w336786 (n C₀ : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ p : w353565 C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [w439130.w181769.w659038,
    w439130.w181769.w861565 (n * (C₀ + 1)) 1 (w439130.w181769.w671588 n C₀) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w580555] with s w946225 hl ⟨ht, _, w513829⟩ p
  have w328581 : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (w439130.w181769.v594492 s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ ≤ (C₀ + 1) * (w439130.w181769.v594492 s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left w946225 (by positivity)
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * (w439130.w181769.v594492 s)) := by gcongr
    _ ≤ s.J := by linarith
theorem _root_.w439130.w181769.w457071 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ k,
    ((s.w253057 C₀ + 1 : ℕ) * (s.v115716 n C₀ k : ℝ)) / s.v115716 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [w439130.w181769.w537993 n (C₀ := C₀) (by omega),
    w439130.w181769.w163605 1 (w439130.w181769.w056155 (by norm_num))] with s ⟨_, _, hb⟩ w513829 k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ w513829
  have base : (1 : ℝ) ≤ s.v929462 n C₀ := (one_le_pow₀ w513829).trans (Nat.le_ceil _)
  have w462571 : (1 : ℝ) ≤ (s.v929462 n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.w253057 C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.w253057 C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have w641148 : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.v929462 n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.v115716, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.v929462 n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.v929462 n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.v929462 n C₀ : ℝ) ^ k * s.v929462 n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith
theorem _root_.w439130.w181769.w070020 : ∀ᶠ s : Sc in w439130.w181769.v620471, (s.w456816 16 : ℝ) = s.w109547 16 ∧ s.w109547 16 * s.lam ^ 4 ≤ 1 ∧ s.w109547 16 ≤ 1 ∧ s.w109547 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.w109547 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.w109547 16 ≤ 1 / 2 := by
  filter_upwards [w439130.w181769.w194841 1 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w687751 80 60 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w665127 324 4 11 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w665127 2 0 16 (w439130.w181769.w056155 (by norm_num))] with s hl w513829 h₁ h₂
  have pos : 0 < s.lam := by linarith
  have w029271 : 0 < s.J := lt_of_lt_of_le (by positivity) w513829
  have w634972 : ∀ c, 0 < s.w109547 c := fun c => by unfold Sc.w109547; positivity
  have ti₁ : ∀ c, s.w109547 c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.w109547 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (w634972 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.w109547, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    calc _ ≤ 80 * (s.lam ^ 20) ^ 3 * (80 * s.lam ^ 60)⁻¹ := by gcongr
      _ = 1 := by field_simp
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (w634972 16).le]
theorem _root_.w439130.w181769.w726587 (a : ℕ)
    (w191378 : 2 * a + 3 ≤ w439130.w181769.v080436.al) : ∀ᶠ s : Sc in w439130.w181769.v620471, 3 + 20 * √(2 * (w439130.w181769.v594492 s) ^ 2 * s.lam + 1) ≤ (w439130.w181769.w485201 s) a * s.lam := by
  filter_upwards [w439130.w181769.w861565 (43 ^ 2) (2 * (a + 1)) (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w580555] with s h ⟨ht, hl, _⟩
  clear w191378
  have root : 43 * (w439130.w181769.v594492 s) ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ (w439130.w181769.v594492 s) * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : ((w439130.w181769.v594492 s) * √s.lam) ^ 2 = (w439130.w181769.v594492 s) ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * (w439130.w181769.v594492 s) ^ 2 * s.lam + 1) ≤ 2 * ((w439130.w181769.v594492 s) * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [w439130.w181769.w485201, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ (w439130.w181769.v594492 s) ^ a * (43 * ((w439130.w181769.v594492 s) * √s.lam)) := by gcongr; linarith
    _ = 43 * (w439130.w181769.v594492 s) ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end w357961.w080701.w565168
