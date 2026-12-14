module

public import P.M38282

@[expose] public section

noncomputable section
namespace w387988.w897473
namespace w295682

open Polynomial

variable {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L] [CharZero L] [Algebra k L]

def w186983 (D : Derivation k K K) (x : K →ₐ[k] L) (f : K) : PowerSeries L :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • x (D^[n] f)

variable (D : Derivation k K K) (x : K →ₐ[k] L)

theorem w697251 (f : K) (n : ℕ) :
    PowerSeries.coeff n (w186983 D x f) = ((n.factorial : ℚ)⁻¹) • x (D^[n] f) := by
  simp [w186983]

theorem w593134 (f : K) :
    PowerSeries.derivative (R := L) (w186983 D x f) = w186983 D x (D f) := by
  ext n
  rw [PowerSeries.coeff_derivative, w697251, w697251, Function.iterate_succ_apply]
  have h : ((n + 1).factorial : L) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  simp only [Rat.smul_def, Nat.factorial_succ, Nat.cast_mul, Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast]
  push_cast
  field_simp

theorem w173906 (f g : K) : w186983 D x (f + g) = w186983 D x f + w186983 D x g := by
  ext n
  simp [w697251, iterate_map_add, smul_add]

theorem w493340 (f g : K) : w186983 D x (f * g) = w186983 D x f * w186983 D x g := by
  ext n
  induction n generalizing f g with
  | zero => rw [PowerSeries.coeff_mul]; simp [w697251]
  | succ n ih =>
    have hn : ((n : L) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine mul_right_cancel₀ hn ?_
    rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, w593134,
      Derivation.leibniz D f g, smul_eq_mul, smul_eq_mul, w173906, map_add, ih, ih,
      (PowerSeries.derivative (R := L)).leibniz, w593134, w593134, smul_eq_mul,
      smul_eq_mul, map_add]

theorem w499689 (c : k) :
    w186983 D x (algebraMap k K c) = PowerSeries.C (algebraMap k L c) := by
  ext n
  rcases n with _ | n
  · simp [w697251]
  · rw [w697251, Function.iterate_succ_apply, Derivation.map_algebraMap, iterate_map_zero, map_zero,
      smul_zero, PowerSeries.coeff_C]
    simp

def w731897 : K →ₐ[k] PowerSeries L where
  toFun := w186983 D x
  map_one' := by simpa using w499689 D x 1
  map_mul' := w493340 D x
  map_zero' := by simpa using w499689 D x 0
  map_add' := w173906 D x
  commutes' c := by
    rw [w499689]
    simp only [MvPowerSeries.algebraMap_apply]
    rfl

theorem w501719 (f : K) : w731897 D x f = w186983 D x f := rfl

theorem w176339 {t : K} (ht : D t = 1) :
    w731897 D x t = PowerSeries.C (x t) + PowerSeries.X := by
  ext n
  rw [w501719, w697251, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · simp
  · simp [ht]
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ht, Derivation.map_one_eq_zero, iterate_map_zero]
    simp

end w295682
end w387988.w897473
