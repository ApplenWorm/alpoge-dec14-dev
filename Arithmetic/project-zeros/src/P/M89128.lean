module

public import P.M26907
public import P.M71969
public import P.M12495

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w497097.w222444 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH w908345 w402844 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      ∑ p ∈ R.w047426, w231743.w.w866283 p * w231743.w226739 p ≤ w231743.a₀ * w231743.x ^ 2 := by
  intro β₀ A a K₀ Q cH w908345 w402844 w066321 c B
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 + 2 * (|G| + 1) := ⟨_, rfl⟩
  have w532320 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨x₁, hx₁⟩ := w553761 (2 * k * (1 + k))
  refine ⟨x₁, fun w231743 R hx => ?_⟩
  obtain ⟨he, hK⟩ := hx₁ w231743.x hx
  have hx0 : 0 < w231743.x := lt_of_lt_of_le (Real.exp_pos 1) he
  have hx1 : 1 ≤ w231743.x := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) he
  have w239942 : 1 ≤ Real.log w231743.x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
  have w767044 : 0 ≤ w231743.h := le_trans (pow_nonneg (by linarith [R.w472339]) _) R.w723118
  have ha₀ : 0 ≤ w231743.a₀ := mul_nonneg w767044 hx0.le
  have hsum : ∑ p ∈ R.w047426, w231743.w.w866283 p * w231743.w226739 p =
      ((w231743.w246276 : ℝ) * w231743.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := by
    calc ∑ p ∈ R.w047426, w231743.w.w866283 p * w231743.w226739 p =
        ∑ p ∈ R.w047426, w231743.w.w866283 p * (fun n : ℕ => (w231743.w246276 : ℝ) * w231743.a₀ / n) (p.1.P : ℕ) := rfl
      _ = ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log P * (fun n : ℕ => (w231743.w246276 : ℝ) * w231743.a₀ / n) P :=
            R.w065697 (fun n : ℕ => (w231743.w246276 : ℝ) * w231743.a₀ / n)
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun P _ => by beta_reduce; ring
  have w533376 : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.w639599.pos
  have hS := w103752 (R.q₀ ^ 2) K₀ w533376
  have hS0 : 0 ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P :=
    Finset.sum_nonneg fun P _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have w160814 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ k * Real.log w231743.x := by
    have w975906 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.w639599.pos
    have hlq : Real.log R.q₀ ≤ 1 + |G| * Real.log w231743.x := by
      have hle : (R.q₀ : ℝ) ≤ 2 * w231743.x ^ G := by rw [hG]; exact R.w993878
      calc Real.log R.q₀ ≤ Real.log (2 * w231743.x ^ G) := Real.log_le_log w975906 hle
        _ = Real.log 2 + G * Real.log w231743.x := by
            rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
        _ ≤ 1 + |G| * Real.log w231743.x := by
            have h2 : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
            have h3 : G * Real.log w231743.x ≤ |G| * Real.log w231743.x :=
              mul_le_mul_of_nonneg_right (le_abs_self G) (by linarith)
            linarith
    rw [Nat.cast_pow, Real.log_pow]
    have : 0 ≤ |G| * Real.log w231743.x := mul_nonneg (abs_nonneg G) (by linarith)
    rw [hk]; push_cast; nlinarith
  have w440793 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have w886785 : ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P ≤
      k * (1 + k) * Real.log w231743.x ^ 2 := by
    have w667721 : 0 ≤ k * Real.log w231743.x := mul_nonneg w532320 (by linarith)
    calc _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := hS
      _ ≤ (k * Real.log w231743.x) * (1 + k * Real.log w231743.x) :=
          mul_le_mul w160814 (by linarith) (by linarith) w667721
      _ ≤ k * (1 + k) * Real.log w231743.x ^ 2 := by
          have t : k * Real.log w231743.x ≤ k * Real.log w231743.x ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) w532320
          nlinarith
  have w125084 : (w231743.w246276 : ℝ) ≤ 2 * w231743.x * Real.log w231743.x ^ 2 := by
    have h0 : 0 ≤ w231743.x * Real.log w231743.x ^ 2 := by positivity
    have h1 : 1 ≤ w231743.x * Real.log w231743.x ^ 2 :=
      one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ w239942)
    have := Nat.ceil_lt_add_one h0
    unfold w177254.w246276
    linarith
  calc ∑ p ∈ R.w047426, w231743.w.w866283 p * w231743.w226739 p
      = ((w231743.w246276 : ℝ) * w231743.a₀) * ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P, Real.log P / P := hsum
    _ ≤ (2 * w231743.x * Real.log w231743.x ^ 2 * w231743.a₀) * (k * (1 + k) * Real.log w231743.x ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_right w125084 ha₀) w886785 hS0
          (mul_nonneg (by positivity) ha₀)
    _ = w231743.a₀ * w231743.x * (2 * k * (1 + k) * Real.log w231743.x ^ 4) := by ring
    _ ≤ w231743.a₀ * w231743.x * w231743.x := mul_le_mul_of_nonneg_left hK (mul_nonneg ha₀ hx0.le)
    _ = w231743.a₀ * w231743.x ^ 2 := by ring

theorem w497097.w047038 :
    ∀ (C : ℝ) (β₀ A a : ℝ) (K₀ Q cH w908345 w402844 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      C * w231743.w.w809109 * R.Z ^ 20 * Real.log (R.Z ^ 20 * (1 + v384309 R.w120706 R.supp +
          w231743.a₀ * w231743.x ^ 5 * Real.sqrt w231743.I) / (w231743.x * (1 + v384309 R.w120706 R.supp))⁻¹) ^ 2 + 10 ≤ w231743.h := by
  intro C β₀ A a K₀ Q cH w908345 w402844 w066321 c B
  refine ⟨6000 * |C| + 2, fun w231743 R hx => ?_⟩
  have hx1 : 1 ≤ w231743.x := by have := abs_nonneg C; linarith
  have hx0 : 0 < w231743.x := by linarith
  have w284325 : 1 ≤ 4 * (a + 30) := by linarith [R.w128842]
  have w094685 : 1 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.w639599.one_lt.le)
  have w449104 : w231743.x ^ (4 * (a + 30)) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) w094685) R.w357577
  have w859824 : w231743.x ≤ R.Z := by
    calc w231743.x = w231743.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 w284325
      _ ≤ R.Z := w449104
  have w858106 : 6000 * |C| + 2 ≤ R.Z := le_trans hx w859824
  have w965683 : 0 ≤ v384309 R.w120706 R.supp := by
    unfold v384309
    exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) (R.w120706 p).w017880
  have w081952 : 1 ≤ R.Z := by linarith [R.w472339]
  have w916902 : |w231743.w.w809109| ≤ R.Z := by
    rcases le_or_gt |w231743.w.w809109| 1 with h | h
    · linarith
    · calc |w231743.w.w809109| = |w231743.w.w809109| ^ 1 := (pow_one _).symm
        _ ≤ |w231743.w.w809109| ^ 10 := pow_le_pow_right₀ h.le (by norm_num)
        _ = w231743.w.w809109 ^ 10 := Even.pow_abs (by decide) _
        _ ≤ R.Z := R.w490487
  have hh : R.Z ^ (10 * w066321 + 100) ≤ w231743.h :=
    le_trans (pow_le_pow_right₀ w081952 (by omega)) R.w723118
  have hI1 : (1 : ℝ) ≤ w231743.I := by exact_mod_cast R.I_pos
  have w939158 : Real.sqrt w231743.I ≤ w231743.I := by
    calc Real.sqrt w231743.I ≤ Real.sqrt ((w231743.I : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = w231743.I := Real.sqrt_sq (by linarith)
  have w573381 : w231743.x ^ 6 * Real.sqrt w231743.I ≤ R.Z := by
    calc w231743.x ^ 6 * Real.sqrt w231743.I ≤ w231743.x ^ 6 * w231743.x ^ a :=
          mul_le_mul_of_nonneg_left (le_trans w939158 w231743.w420302) (by positivity)
      _ = w231743.x ^ ((6 : ℝ) + a) := by
          rw [Real.rpow_add hx0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.w128842])
      _ ≤ R.Z := w449104
  exact w247988 C R.Z w231743.h (v384309 R.w120706 R.supp) w231743.x (Real.sqrt w231743.I) w231743.w.w809109 w066321 R.w472339 w858106 hx1 w859824
    w965683 R.w064146 w916902 hh (Real.sqrt_nonneg _) w573381

end w920300
