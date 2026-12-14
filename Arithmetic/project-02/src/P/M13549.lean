import P.M12227
import P.M86677
import P.M57646

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w622358

variable {F : Type} [Field F] [NumberField F]

theorem w510427 {R : Type} [CommRing R] (s : R) : w453264 s * w453264 (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w453264, Matrix.mul_apply, Fin.sum_univ_two]

theorem w363370 {R : Type} [CommRing R] (s : R) (e : ℕ) :
    Function.Injective (w741098 (w453264 s) e).mulVec := by
  have h : w741098 (w453264 (-s)) e * w741098 (w453264 s) e = 1 := by
    rw [← w582074, w510427, w593872]
  intro v w hvw
  have := congrArg (w741098 (w453264 (-s)) e).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using this

theorem w760553 (s : 𝓞 F) (p n q : ℕ) :
    house (((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F)) : F) ≤ n * house (s : F) ^ p := by
  have : ((s ^ p * (n : 𝓞 F) * 1 ^ q : 𝓞 F) : F) = (n : F) * (s : F) ^ p := by
    push_cast
    ring
  rw [this, house_nat_mul]
  gcongr
  exact (house_pow _ _).le

theorem w518527 (s : 𝓞 F) (e : ℕ) (k i : Fin e) :
    w168457 (w741098 (w453264 s) e k i) ≤ e * (Real.log 2 + w168457 s) := by
  set m : ℝ := max 1 (house (s : F)) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have w023342 : w741098 (w453264 s) e k i = s ^ ((i : ℕ) - k) * ((i : ℕ).choose k : 𝓞 F) * 1 ^ (e - 1 - i) :=
    w339620.w073339 s 1 k i
  have hch : ((i : ℕ).choose k : ℝ) ≤ 2 ^ e := by
    have h1 := Nat.choose_le_two_pow (i : ℕ) k
    have h2 : 2 ^ (i : ℕ) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) i.2.le
    exact_mod_cast h1.trans h2
  have w462571 : house (s : F) ^ ((i : ℕ) - k) ≤ m ^ e :=
    (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ hm1 (by omega))
  have hB : 1 ≤ 2 ^ e * m ^ e := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hm1)
  have hle : max 1 (house ((w741098 (w453264 s) e k i : 𝓞 F) : F)) ≤ 2 ^ e * m ^ e := by
    refine max_le hB ?_
    rw [w023342]
    refine (w760553 s _ _ _).trans ?_
    exact mul_le_mul hch w462571 (pow_nonneg (house_nonneg _) _) (by positivity)
  have w463900 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at w463900
  unfold w168457
  rw [← hm]
  linarith

end w622358

theorem w615126 : w622358 := by
  intro A s e S hS
  have h := A.dg.w120347 (w741098 (w453264 s) e) S (e * (Real.log 2 + w168457 s)) hS
    (w622358.w363370 s e) (w622358.w518527 s e)
  rwa [Fintype.card_fin] at h

end w439130.w906888.v602443.w514021
