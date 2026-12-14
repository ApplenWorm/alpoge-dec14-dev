module

public import P.M48366

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w933446

open w883580 w357961 w357961.w080701 w903466

theorem w280187 {sc : w816080} (hT : w841544 sc) : 2 ≤ sc.T := by
  have h : (10 : ℝ) ≤ 10 ^ 5000 := by
    calc (10 : ℝ) = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h1 : (10 : ℝ) ^ 5000 ≤ sc.T := by unfold w841544 at hT; exact hT.1
  exact le_trans (by norm_num : (2 : ℝ) ≤ 10) (h.trans h1)

theorem w065760 {a b c : ℝ} (ha : 1 ≤ a) (hc : 2 ≤ c) (h : a * c ≤ b) : a ≤ ⌊b⌋₊ := by
  have h1 := Nat.sub_one_lt_floor b
  have h2 := mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ a)
  linarith

theorem w819454 {sc : w816080} (hT : w841544 sc) :
    ∃ K : ℕ, 0 < K ∧ sc.T ^ 10 ≤ (K : ℝ) ∧ Real.log K ≤ 11 * Real.log sc.T := by
  have w944431 := w280187 hT
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w957931 : 1 ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have hpos : 0 < ⌈sc.T ^ 10⌉₊ := Nat.ceil_pos.2 (by linarith)
  refine ⟨⌈sc.T ^ 10⌉₊, hpos, Nat.le_ceil _, ?_⟩
  have hK : (⌈sc.T ^ 10⌉₊ : ℝ) ≤ sc.T ^ 11 := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    have h2 : sc.T ^ 11 = sc.T ^ 10 * sc.T := by ring
    have h3 := mul_le_mul_of_nonneg_left w944431 (by linarith : (0 : ℝ) ≤ sc.T ^ 10)
    linarith
  have hK0 : (0 : ℝ) < ⌈sc.T ^ 10⌉₊ := by exact_mod_cast hpos
  calc Real.log ⌈sc.T ^ 10⌉₊ ≤ Real.log (sc.T ^ 11) := Real.log_le_log hK0 hK
    _ = 11 * Real.log sc.T := by rw [Real.log_pow]; push_cast; ring

theorem w059625 {sc : w816080} (hT : w841544 sc) {σ : Type} {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {lo U : ℝ} (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (w908310 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (w297251 : σ ⊕ σ → ℕ) [∀ s, NeZero (w297251 s)]
    (w717004 : ∀ s, ((Sum.elim q q' s : ℕ) : ℝ) * sc.T ^ 10 ≤ w297251 s)
    (w996859 : ∀ s, lo ≤ Real.log (w297251 s) ∧ Real.log (w297251 s) ≤ U - 10 * Real.log sc.T) :
    ∃ Q₀ Q' : σ → ℕ, (∀ α, 0 < Q₀ α) ∧ (∀ α, 0 < Q' α) ∧ ∀ α,
      (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U ∧
      (q α : ℝ) * sc.T ^ 10 ≤ Q' α ∧ lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U ∧
      (Q' α : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧ (w297251 (Sum.inl α) : ℝ) * sc.T ^ 4 ≤ Q₀ α ∧
      (w297251 (Sum.inr α) : ℝ) * sc.T ^ 4 ≤ Q' α := by
  have w944431 := w280187 hT
  have w404670 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w462571 : ∀ k : ℕ, 1 ≤ k → 2 ≤ sc.T ^ k := fun k hk =>
    w944431.trans ((pow_one sc.T).symm.le.trans (pow_le_pow_right₀ w857782 hk))
  have w966046 : 0 < Real.exp U := Real.exp_pos U
  have w798747 : 0 < sc.T ^ 5 := pow_pos w404670 5
  have hY : Real.exp U / sc.T ^ 5 * sc.T ^ 5 = Real.exp U := div_mul_cancel₀ _ w798747.ne'
  have w597482 : 0 ≤ Real.exp U / sc.T ^ 5 := div_nonneg w966046.le w798747.le
  have w507110 : ∀ s, (1 : ℝ) ≤ w297251 s := fun s => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have w094685 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have w252615 : ∀ s, (w297251 s : ℝ) * sc.T ^ 10 ≤ Real.exp U := fun s => by
    have h0 : (0 : ℝ) < w297251 s := by linarith [w507110 s]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos w404670 10)), Real.log_mul h0.ne' (pow_pos w404670 10).ne',
      Real.log_pow]
    push_cast
    linarith [(w996859 s).2]
  have hqX : ∀ α, (q α : ℝ) * sc.T ^ 30 ≤ Real.exp U := fun α => by
    have h0 : (0 : ℝ) < q α := by linarith [w094685 α]
    rw [← Real.log_le_iff_le_exp (mul_pos h0 (pow_pos w404670 30)), Real.log_mul h0.ne' (pow_pos w404670 30).ne',
      Real.log_pow]
    push_cast
    linarith [w908310 α]
  have w749660 : ∀ s, (w297251 s : ℝ) * sc.T ^ 5 ≤ Real.exp U / sc.T ^ 5 := fun s => by
    refine le_of_mul_le_mul_right ?_ w798747
    rw [hY]
    calc (w297251 s : ℝ) * sc.T ^ 5 * sc.T ^ 5 = w297251 s * sc.T ^ 10 := by ring
      _ ≤ _ := w252615 s
  have w166180 : ∀ α, (q α : ℝ) * sc.T ^ 25 ≤ Real.exp U / sc.T ^ 5 := fun α => by
    refine le_of_mul_le_mul_right ?_ w798747
    rw [hY]
    calc (q α : ℝ) * sc.T ^ 25 * sc.T ^ 5 = q α * sc.T ^ 30 := by ring
      _ ≤ _ := hqX α
  have w679150 : ∀ α, (1 : ℝ) ≤ q α * sc.T ^ 10 := fun α => one_le_mul_of_one_le_of_one_le (w094685 α) (one_le_pow₀ w857782)
  have w989470 : ∀ s, (1 : ℝ) ≤ w297251 s * sc.T ^ 4 := fun s => one_le_mul_of_one_le_of_one_le (w507110 s) (one_le_pow₀ w857782)
  have hA : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U⌋₊ := fun α =>
    w065760 (w679150 α) (w462571 20 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 20 = q α * sc.T ^ 30 := by ring
            _ ≤ _ := hqX α)
  have hD : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun α =>
    w065760 (w679150 α) (w462571 15 (by norm_num))
      (by calc (q α : ℝ) * sc.T ^ 10 * sc.T ^ 15 = q α * sc.T ^ 25 := by ring
            _ ≤ _ := w166180 α)
  have w216735 : ∀ s, (w297251 s : ℝ) ≤ ⌊Real.exp U⌋₊ := fun s =>
    w065760 (w507110 s) (w462571 10 (by norm_num)) (w252615 s)
  have w941570 : ∀ s, (w297251 s : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := fun s =>
    w065760 (w507110 s) (w462571 5 (by norm_num)) (w749660 s)
  refine ⟨fun _ => ⌊Real.exp U⌋₊, fun _ => ⌊Real.exp U / sc.T ^ 5⌋₊, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U⌋₊ by linarith [hA α, w679150 α])
  · exact_mod_cast (show (0 : ℝ) < ⌊Real.exp U / sc.T ^ 5⌋₊ by linarith [hD α, w679150 α])
  have hX1 : (0 : ℝ) < ⌊Real.exp U⌋₊ := by linarith [hA α, w679150 α]
  have w722820 : (1 : ℝ) ≤ ⌊Real.exp U / sc.T ^ 5⌋₊ := by linarith [hD α, w679150 α]
  have w651264 : Real.exp U / sc.T ^ 5 ≤ Real.exp U := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ w857782 : (1 : ℝ) ≤ sc.T ^ 5) w597482
    linarith
  have w345303 : Real.log ⌊Real.exp U⌋₊ ≤ U :=
    (Real.log_le_log hX1 (Nat.floor_le w966046.le)).trans_eq (Real.log_exp U)
  have w146394 : Real.log ⌊Real.exp U / sc.T ^ 5⌋₊ ≤ U :=
    (Real.log_le_log (by linarith) ((Nat.floor_le w597482).trans w651264)).trans_eq (Real.log_exp U)
  refine ⟨hA α, (w996859 _).1.trans (Real.log_le_log (by linarith [w507110 (Sum.inl α)]) (w216735 _)), w345303, hD α,
    (w996859 _).1.trans (Real.log_le_log (by linarith [w507110 (Sum.inl α)]) (w941570 _)), w146394, ?_, ?_, ?_⟩
  · refine w065760 (one_le_mul_of_one_le_of_one_le w722820 (one_le_pow₀ w857782)) w944431 ?_
    calc (⌊Real.exp U / sc.T ^ 5⌋₊ : ℝ) * sc.T ^ 4 * sc.T = ⌊Real.exp U / sc.T ^ 5⌋₊ * sc.T ^ 5 := by ring
      _ ≤ Real.exp U / sc.T ^ 5 * sc.T ^ 5 := mul_le_mul_of_nonneg_right (Nat.floor_le w597482) w798747.le
      _ = Real.exp U := hY
  · refine w065760 (w989470 _) (w462571 6 (by norm_num)) ?_
    calc (w297251 (Sum.inl α) : ℝ) * sc.T ^ 4 * sc.T ^ 6 = w297251 (Sum.inl α) * sc.T ^ 10 := by ring
      _ ≤ _ := w252615 _
  · refine w065760 (w989470 _) w944431 ?_
    calc (w297251 (Sum.inr α) : ℝ) * sc.T ^ 4 * sc.T = w297251 (Sum.inr α) * sc.T ^ 5 := by ring
      _ ≤ _ := w749660 _

end w920300.w648824.w933446
