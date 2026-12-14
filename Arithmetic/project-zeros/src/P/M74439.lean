module

public import P.M41934

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580
open w357961

variable {w : w178017} {sc : w816080} {g : w566519} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → v088177 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.w514595 sc (q α) (S α).w321324} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

theorem w915330 (ST : w621322 w sc g S hi q J P s cS) (hq : ∀ α, Real.log (q α) ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ 1 / (ST.h : ℝ) ≤ 4 * (sc.T ^ 40)⁻¹ ∧ 2 / (ST.h : ℝ) ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (Fintype.card (ZMod (ST.h * ST.D α))) ≤ ST.w454187.T) ∧
      ∀ α (d : ZMod (ST.h * ST.D α)), |(((-((P : ℤ) * (d.val : ℤ))) : ℤ) : ℝ)| ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  have w462345 : 0 < sc.T ^ 40 := pow_pos w404670 40
  have hh : sc.T ^ 40 ≤ (ST.h : ℝ) := ST.w712866
  have hinv : (ST.h : ℝ)⁻¹ ≤ (sc.T ^ 40)⁻¹ := inv_anti₀ w462345 hh
  have w114572 : 0 ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.mpr w462345.le
  have hP : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
  have w258905 : (sc.T ^ 40)⁻¹ * sc.T ^ 41 = sc.T := by
    rw [show sc.T ^ 41 = sc.T ^ 40 * sc.T by ring, ← mul_assoc, inv_mul_cancel₀ w462345.ne', one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have w306891 : (16 : ℝ) ≤ sc.T ^ 40 :=
      calc (16 : ℝ) ≤ sc.T := by linarith
        _ ≤ sc.T ^ 40 := le_self_pow₀ w857782 (by norm_num)
    have : (sc.T ^ 40)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) w306891
    linarith
  · rw [one_div]; linarith
  · rw [div_eq_mul_inv]; linarith
  · intro α
    rw [ZMod.card, ST.w491744.2.2.2.2]
    have hpos : (0 : ℝ) < ((ST.h * ST.D α : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.h * ST.D α))
    have hle : ((ST.h * ST.D α : ℕ) : ℝ) ≤ (q α : ℝ) := by
      have h1 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ w857782
      have h2 : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
      calc ((ST.h * ST.D α : ℕ) : ℝ) = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by push_cast; ring
        _ ≤ (P : ℝ) * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
        _ = (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.w261954 α
    have w463900 : Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤ Real.log (q α) := Real.log_le_log hpos hle
    linarith [hq α]
  · intro α d
    have w573381 : (d.val : ℝ) ≤ (ST.h : ℝ) * ST.D α := by
      have := (ZMod.val_lt d).le
      exact_mod_cast this
    have hX : (0 : ℝ) ≤ (P : ℝ) * ST.h * ST.D α := by positivity
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    calc (P : ℝ) * (d.val : ℝ) ≤ (P : ℝ) * ((ST.h : ℝ) * ST.D α) := by gcongr
      _ = (P : ℝ) * ST.h * ST.D α := by ring
      _ ≤ 4 * sc.T * ((P : ℝ) * ST.h * ST.D α) := by nlinarith
      _ = 4 * (sc.T ^ 40)⁻¹ * ((P : ℝ) * ST.h * ST.D α * sc.T ^ 41) := by
        rw [show 4 * (sc.T ^ 40)⁻¹ * ((P : ℝ) * ST.h * ST.D α * sc.T ^ 41) =
          4 * ((P : ℝ) * ST.h * ST.D α) * ((sc.T ^ 40)⁻¹ * sc.T ^ 41) by ring, w258905]
        ring
      _ ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by gcongr; exact ST.w261954 α

end w883580
