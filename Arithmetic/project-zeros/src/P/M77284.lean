module
public import P.M03453
public import P.M94009

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w027765

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

def w692009 : Prop :=
  ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {w272274 Q q₁ : ℕ} [NeZero w272274] [NeZero Q] [NeZero q₁],
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q ≤ w272274 → w683295 ≤ Real.log w272274 →
    Real.log w272274 + Real.log h + 40 * Real.log sc.T ≤ US → Real.log q₁ ≤ z →
    ∃ Q₂ w877360 Q₃ : ℕ, ∃ _ : NeZero Q₂, ∃ _ : NeZero w877360, ∃ _ : NeZero Q₃,
      h * sc.T ^ 2 * Q ≤ Q₂ ∧ 4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * Q₂ ≤ w877360 ∧ (q₁ : ℝ) * sc.T ^ 10 ≤ w877360 ∧
      (w877360 : ℝ) * sc.T ^ 10 ≤ Q₃ ∧ w683295 ≤ Real.log w877360 ∧ Real.log w877360 + 10 * Real.log sc.T ≤ US ∧
      Real.log Q₃ ≤ US ∧ Nonempty (∀ x : w386538 Φ β r, w.w514595 sc w877360 ((w772776 (β := β) h η k₀ x).w321324 h η)) ∧
      Nonempty (∀ x : w386538 Φ β r, w.w514595 sc Q₃ ((w772776 (β := β) h η k₀ x).w321324 h η))

theorem w292984 : w692009 := by
  refine ⟨2000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc w272274 Q q₁ _ _ _ hN hR w556976 hl₁ hl₂ w187761
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.w350050.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one w857782
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w141982 : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num)
      (le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT)
  clear hT
  have w358858 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w523725 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ w857782 (by norm_num : 2 ≤ 2000)) hR.env.w935568
  have w972073 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ w857782
  have w420040 : 1 ≤ h := le_trans w972073 w523725
  have w767044 : 0 < h := lt_of_lt_of_le zero_lt_one w420040
  have w570767 : 0 ≤ Real.log h := Real.log_nonneg w420040
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  set f : ℝ := 4 ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 with w388461
  have hf1 : 1 ≤ f :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith [(Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ _)]))
      w957931
  have w146387 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have w119386 : (1 : ℝ) ≤ w272274 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne w272274)
  have w094685 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
  have w063902 : Real.log q₁ + 10 * Real.log sc.T ≤ US - 30 * Real.log sc.T := by
    have h1 := hR.w883062
    have h2 := hR.w211571
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    linarith
  set x₂ : ℝ := h * sc.T ^ 2 * Q with hx₂
  have w276221 : 1 ≤ x₂ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w420040 w972073) w146387
  set Q₂ : ℕ := ⌈x₂⌉₊ with w129966
  have w853590 : x₂ ≤ Q₂ := Nat.le_ceil _
  have w713942 : (Q₂ : ℝ) ≤ 2 * x₂ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have w909286 : NeZero Q₂ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have w201064 : (0 : ℝ) ≤ Q₂ := Nat.cast_nonneg _
  set y : ℝ := max (max (f * Q₂) (q₁ * sc.T ^ 10)) w272274 with hy
  have hy1 : 1 ≤ y := le_trans w119386 (le_max_right _ _)
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  set w877360 : ℕ := ⌈y⌉₊ with w551537
  have w532918 : y ≤ w877360 := Nat.le_ceil _
  have w172548 : (w877360 : ℝ) ≤ 2 * y := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have w926221 : NeZero w877360 := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  have w819439 : (0 : ℝ) < w877360 := lt_of_lt_of_le hy0 w532918
  set x₃ : ℝ := (w877360 : ℝ) * sc.T ^ 10 with hx₃
  have w336874 : 1 ≤ x₃ := one_le_mul_of_one_le_of_one_le (by linarith) w957931
  set Q₃ : ℕ := ⌈x₃⌉₊ with w128724
  have w612712 : x₃ ≤ Q₃ := Nat.le_ceil _
  have w895918 : (Q₃ : ℝ) ≤ 2 * x₃ := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have w792291 : NeZero Q₃ := ⟨(Nat.ceil_pos.2 (by linarith)).ne'⟩
  set B : ℝ := US - 30 * Real.log sc.T + Real.log 2 with hB
  have w237824 : y ≤ Real.exp B := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      have e1 : f * Q₂ ≤ 2 * h * sc.T ^ 2 * w272274 := by
        calc f * Q₂ ≤ f * (2 * x₂) := mul_le_mul_of_nonneg_left w713942 (by linarith)
          _ = 2 * h * sc.T ^ 2 * (f * Q) := by rw [hx₂]; ring
          _ ≤ 2 * h * sc.T ^ 2 * w272274 := mul_le_mul_of_nonneg_left w556976 (by positivity)
      have e2 : Real.log (2 * h * sc.T ^ 2 * w272274) = Real.log 2 + Real.log h + 2 * Real.log sc.T + Real.log w272274 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow]
        push_cast; ring
      have w694113 := Real.log_le_log (by positivity) e1
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      linarith
    · rw [← Real.log_le_iff_le_exp (by positivity)]
      linarith
  have w289965 : Real.log y ≤ B := (Real.log_le_iff_le_exp hy0).2 w237824
  have w747783 : Real.log w877360 ≤ Real.log 2 + B := by
    have := Real.log_le_log w819439 w172548
    rw [Real.log_mul (by norm_num) (by positivity)] at this
    linarith
  have w449506 : Real.log Q₃ ≤ Real.log 2 + Real.log w877360 + 10 * Real.log sc.T := by
    have := Real.log_le_log (by positivity) w895918
    rw [Real.log_mul (by norm_num) (by positivity), hx₃, Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at this
    push_cast at this
    linarith
  have w515891 : (w272274 : ℝ) ≤ w877360 := le_trans (le_max_right _ _) w532918
  have w878141 : w683295 ≤ Real.log w877360 := hl₁.trans (Real.log_le_log (by positivity) w515891)
  have w611361 : Real.log w877360 + 10 * Real.log sc.T ≤ US := by linarith
  have w696310 : Real.log Q₃ ≤ US := by linarith
  have w148584 : (w877360 : ℝ) ≤ Q₃ := le_trans (le_mul_of_one_le_right (by positivity) w957931) w612712
  have w931340 : w683295 ≤ Real.log Q₃ := w878141.trans (Real.log_le_log w819439 w148584)
  have w328581 : ∀ x : w386538 Φ β r, Nonempty (w.w514595 sc w877360 ((w772776 (β := β) h η k₀ x).w321324 h η)) := fun x =>
    (hR.w746093 _ (w135500 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 w877360 w878141 (by linarith)
  have w061976 : ∀ x : w386538 Φ β r, Nonempty (w.w514595 sc Q₃ ((w772776 (β := β) h η k₀ x).w321324 h η)) := fun x =>
    (hR.w746093 _ (w135500 hN _ (Nat.lt_succ_iff.mp x.2.isLt))).1 Q₃ w931340 w696310
  refine ⟨Q₂, w877360, Q₃, w909286, w926221, w792291, w853590, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) w532918,
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w532918, w612712, w878141, w611361, w696310,
    ⟨fun x => (w328581 x).some⟩, ⟨fun x => (w061976 x).some⟩⟩

end w920300.v468098.w990366.w027765
