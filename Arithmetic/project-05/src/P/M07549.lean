module

public import P.M45816

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
open w903466

theorem w433810 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : v489123 η ≤ η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ pos]
  nlinarith

theorem w123383 : ∀ᶠ s : Sc in v620471, v489123 s.v066965 ≤ 1 / 100 ∧ (w999028 s.v066965 s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [w028810 10, w194841 0] with s ht hl
  have h₀ : 0 ≤ s.v066965 := sq_nonneg _
  have h₁ : s.v066965 ≤ 1 / 100 :=
    calc s.v066965 ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(w433810 h₀ (by linarith)).trans h₁, ?_⟩
  rw [w999028, Real.coe_toNNReal _ (by unfold v579514; positivity), v579514]
  nlinarith

theorem w922450 {C₀ : ℕ} (h₀ : 10 ≤ C₀) {J : ℝ} (w513829 : 1 ≤ J) (p : w353565 C₀ J) : J ^ 2 ≤ (p.1 : ℕ) :=
  (pow_le_pow_right₀ w513829 (by omega)).trans p.2.1

open Classical in
theorem w446868 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (m : ℕ) (c : K) :
    (Finset.univ.filter fun i : Fin (m + 1) => w748927 K i = c).card ≤ (m + 1) / p + 1 := by
  rw [← Finset.card_range ((m + 1) / p + 1)]
  refine Finset.card_le_card_of_injOn (fun i => ((i : ℕ) + 1) / p) (fun i _ => ?_) fun i hi j hj e => ?_
  · exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right i.2)))
  · have mod : (i : ℕ) + 1 ≡ j + 1 [MOD p] :=
      (CharP.natCast_eq_natCast K p).1 ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
    have : (i : ℕ) + 1 = j + 1 := by
      rw [← Nat.div_add_mod (i + 1) p, ← Nat.div_add_mod (j + 1) p, mod, show (i + 1) / p = (j + 1) / p from e]
    exact Fin.ext (by omega)

theorem w785398 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ p : w353565 C₀ s.J,
    v234420 (w748927 (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.w253057 C₀)) s.J⁻¹ := by
  filter_upwards [w163605 2] with s w513829 p c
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

theorem w566135 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ) : ∀ᶠ s : Sc in v620471, ∀ k' ≤ k,
    100 * Real.log (s.v115716 n C₀ k') ≤ s.t ^ 3 := by
  filter_upwards [w537993 n (C₀ := C₀) (by omega), w028810 (100 * (k * ((n + 4) * C₀ + 21) + 2)), w028810 1, w163605 1]
    with s ⟨_, hD, _⟩ ht h1 w513829 k' hk
  have base : (1 : ℝ) ≤ s.v929462 n C₀ := (one_le_pow₀ w513829).trans (Nat.le_ceil _)
  have w462571 : (1 : ℝ) ≤ (s.v929462 n C₀ : ℝ) ^ k := one_le_pow₀ base
  have w280941 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.v115716 n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * s.t :=
    calc Real.log (s.v115716 n C₀ k') ≤ Real.log (3 * (s.v929462 n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.v115716]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.w637976 n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.w637976]
      _ ≤ 2 * s.t + k * (((n + 4) * C₀ + 21) * s.t) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * s.t := by linarith
    _ ≤ s.t * s.t := by gcongr
    _ ≤ s.t ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)

theorem w336786 (n C₀ : ℕ) : ∀ᶠ s : Sc in v620471, ∀ p : w353565 C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [w861565 (n * (C₀ + 1)) 1, w580555] with s hl ⟨ht, _, w513829⟩ p
  have w328581 : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * s.t) := by gcongr
    _ ≤ s.J := by linarith

theorem w457071 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in v620471, ∀ k,
    ((s.w253057 C₀ + 1 : ℕ) * (s.v115716 n C₀ k : ℝ)) / s.v115716 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [w537993 n (C₀ := C₀) (by omega), w163605 1] with s ⟨_, _, hb⟩ w513829 k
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

theorem w070020 : ∀ᶠ s : Sc in v620471, (s.w456816 16 : ℝ) = s.w109547 16 ∧ s.w109547 16 * s.lam ^ 4 ≤ 1 ∧ s.w109547 16 ≤ 1 ∧ s.w109547 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.w109547 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.w109547 16 ≤ 1 / 2 := by
  filter_upwards [w194841 1, w687751 80 60, w665127 324 4 11, w665127 2 0 16] with s hl w513829 h₁ h₂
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

theorem w726587 (a : ℕ) : ∀ᶠ s : Sc in v620471, 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) ≤ s.w485201 a * s.lam := by
  filter_upwards [w861565 (43 ^ 2) (2 * (a + 1)), w580555] with s h ⟨ht, hl, _⟩
  have root : 43 * s.t ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ s.t * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : (s.t * √s.lam) ^ 2 = s.t ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * s.t ^ 2 * s.lam + 1) ≤ 2 * (s.t * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [Sc.w485201, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ s.t ^ a * (43 * (s.t * √s.lam)) := by gcongr; linarith
    _ = 43 * s.t ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)

end w357961.w080701.w565168
