module
public import P.M32276
public import P.M48304

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {sc : w816080} {g : w566519} {w501155 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → v088177 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.w514595 sc w501155 (q α) (S α).w321324}
  {p : v921748 L} {s : σ → ℝ} {cS : ℕ}

theorem w915330 (ST : w621322 w sc g w501155 S hi q J p s cS)
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) {π : 𝓞 L} (w651083 : NumberField.house (π : L) ≤ sc.T) (hW : w.w809109 ^ 10 ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      2 * (Fintype.card w.D : ℝ) / ST.h ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (Fintype.card (w778835 w.D (ST.h * ST.D α))) ≤ ST.w454187.T) ∧
      ∀ α (x : w778835 w.D (ST.h * ST.D α)),
        (Fintype.card w.D : ℝ) * w154501 (w.v072991 w501155) (-(π * w136914 (w.v072991 w501155) x)) ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have w462345 : 0 < sc.T ^ 40 := pow_pos w404670 40
  have w114572 : 0 ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.mpr w462345.le
  have w258905 : (sc.T ^ 40)⁻¹ * sc.T ^ 41 = sc.T := by
    rw [show sc.T ^ 41 = sc.T ^ 40 * sc.T by ring, ← mul_assoc, inv_mul_cancel₀ w462345.ne', one_mul]
  have hh : sc.T ^ 41 ≤ (ST.h : ℝ) := ST.w712866
  have w767044 : (0 : ℝ) < ST.h := lt_of_lt_of_le (pow_pos w404670 41) hh
  have hb : w358406 (w.v072991 w501155) w.w809109 := w.w949725.w451471 w501155
  have hc1 : 1 ≤ w.w809109 := hb.one_le
  have hc0 : 0 ≤ w.w809109 := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := hb.card_le
  have w148024 : w.w809109 ^ 4 ≤ sc.T := le_trans (pow_le_pow_right₀ hc1 (by norm_num)) hW
  have w251034 : w.w809109 ≤ sc.T := le_trans (le_self_pow₀ hc1 (by norm_num)) w148024
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans hdc w251034
  have w954294 : (Fintype.card w.D : ℝ) / ST.h ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ w767044]
    calc (Fintype.card w.D : ℝ) ≤ sc.T := hd
      _ = (sc.T ^ 40)⁻¹ * sc.T ^ 41 := w258905.symm
      _ ≤ (sc.T ^ 40)⁻¹ * ST.h := mul_le_mul_of_nonneg_left hh w114572
  have h3 : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ w857782
  have w405886 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ w857782
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have w306891 : (16 : ℝ) ≤ sc.T ^ 40 :=
      calc (16 : ℝ) ≤ sc.T := by linarith
        _ ≤ sc.T ^ 40 := le_self_pow₀ w857782 (by norm_num)
    have : (sc.T ^ 40)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) w306891
    linarith
  · linarith
  · rw [mul_div_assoc]; linarith
  · intro α
    have hcard : Fintype.card (w778835 w.D (ST.h * ST.D α)) = (ST.h * ST.D α) ^ Fintype.card w.D := by
      simp [w778835, ZMod.card]
    rw [hcard, Nat.cast_pow, Real.log_pow, ST.w491744.2.2.2.2]
    have hpos : (0 : ℝ) < ((ST.h * ST.D α : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.h * ST.D α))
    have hle : ((ST.h * ST.D α : ℕ) : ℝ) ≤ (q α : ℝ) := by
      have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
      calc ((ST.h * ST.D α : ℕ) : ℝ) = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by push_cast; ring
        _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h3 hX) w405886 zero_le_one (by positivity)
        _ = sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.w261954 α
    have w463900 : Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤ Real.log (q α) := Real.log_le_log hpos hle
    have hmul : (Fintype.card w.D : ℝ) * Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤
        (Fintype.card w.D : ℝ) * Real.log (q α) := mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _)
    linarith [hq α]
  · intro α x
    have hneg : w154501 (w.v072991 w501155) (-(π * w136914 (w.v072991 w501155) x)) = w154501 (w.v072991 w501155) (π * w136914 (w.v072991 w501155) x) := by
      simp only [w154501, map_neg, Finsupp.neg_apply, Int.natAbs_neg]
    rw [hneg]
    have hm := hb.w387984 π (w136914 (w.v072991 w501155) x)
    have hiv : (w154501 (w.v072991 w501155) (w136914 (w.v072991 w501155) x) : ℝ) ≤ (ST.h : ℝ) * ST.D α := by
      have := (w861661 (w.v072991 w501155) x).le
      exact_mod_cast this
    have hX : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
    have hc3 : 0 ≤ w.w809109 ^ 3 := pow_nonneg hc0 3
    have w551810 : 0 ≤ w.w809109 ^ 3 * sc.T := mul_nonneg hc3 w404670.le
    have hA : w.w809109 ^ 3 * NumberField.house (π : L) * (w154501 (w.v072991 w501155) (w136914 (w.v072991 w501155) x) : ℝ) ≤
        w.w809109 ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) :=
      mul_le_mul (mul_le_mul_of_nonneg_left w651083 hc3) hiv (Nat.cast_nonneg _) w551810
    have w828013 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ w857782 (by norm_num)
    have h2 : sc.T * sc.T ≤ 4 * sc.T ^ 3 * sc.T := by nlinarith
    calc (Fintype.card w.D : ℝ) * (w154501 (w.v072991 w501155) (π * w136914 (w.v072991 w501155) x) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * (w.w809109 ^ 3 * NumberField.house (π : L) *
            (w154501 (w.v072991 w501155) (w136914 (w.v072991 w501155) x) : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
      _ ≤ (Fintype.card w.D : ℝ) * (w.w809109 ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
      _ ≤ w.w809109 * (w.w809109 ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α)) :=
          mul_le_mul_of_nonneg_right hdc (mul_nonneg w551810 hX)
      _ = w.w809109 ^ 4 * sc.T * ((ST.h : ℝ) * ST.D α) := by ring
      _ ≤ sc.T * sc.T * ((ST.h : ℝ) * ST.D α) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w148024 w404670.le) hX
      _ ≤ 4 * sc.T ^ 3 * sc.T * ((ST.h : ℝ) * ST.D α) := mul_le_mul_of_nonneg_right h2 hX
      _ = 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) := by
          rw [show 4 * (sc.T ^ 40)⁻¹ * (sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41) =
            4 * sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * ((sc.T ^ 40)⁻¹ * sc.T ^ 41) by ring, w258905]
          ring
      _ ≤ 4 * (sc.T ^ 40)⁻¹ * q α := mul_le_mul_of_nonneg_left (ST.w261954 α) (by positivity)

end w883580.Field.v690086
