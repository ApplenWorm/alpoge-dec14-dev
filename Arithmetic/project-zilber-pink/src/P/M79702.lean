import Mathlib
import P.M33870
import P.M00242
import P.M92638

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open Ideal Classical in
noncomputable def w563351 (c : w043154 K) (a : 𝓞 K) : ℂ :=
  if a = 0 then (if c.modulus = ⊤ then 1 else 0) else c.toFun (span {a}) * w194233 c.w340140 (a : K)

noncomputable def w753007 (c : w043154 K) : ℂ :=
  (Nat.card (𝓞 K ⧸ c.modulus) : ℂ)⁻¹ * ∑ᶠ x : 𝓞 K ⧸ c.modulus, w563351 c (Quotient.out x)

open Ideal in
private theorem w026282 (c : w043154 K) (h : c.modulus = ⊤) {b : 𝓞 K} (hb : b ≠ 0) :
    c.toFun (span {b}) = w194233 c.w340140 (b : K) := by
  have hm : b - 1 ∈ c.modulus := by rw [h]; exact Submodule.mem_top
  rw [c.map_span b hb hm]
  rfl

omit [NumberField K] in
private theorem w363675 {a : 𝓞 K} (ha : a ≠ 0) : (a : K) ≠ 0 := by
  exact_mod_cast ha

open Ideal Classical in
theorem w577049 (c : w043154 K) (a b : 𝓞 K) : w563351 c (a * b) = w563351 c a * w563351 c b := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      simp only [w563351, mul_zero, ite_true]
      split_ifs <;> simp
    · simp only [w563351, zero_mul, ite_true, if_neg hb]
      split_ifs with h
      · rw [w026282 c h hb, w332677 _ (w363675 hb), one_mul]
      · simp
  · by_cases hb : b = 0
    · subst hb
      simp only [w563351, mul_zero, ite_true, if_neg ha]
      split_ifs with h
      · rw [w026282 c h ha, w332677 _ (w363675 ha), mul_one]
      · simp
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      simp only [w563351, if_neg ha, if_neg hb, if_neg hab]
      rw [← Ideal.span_singleton_mul_span_singleton, c.map_mul]
      have : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by push_cast; rfl
      rw [this, w267353 _ (w363675 ha) (w363675 hb)]
      ring

open Ideal Classical in
theorem w288902 (c : w043154 K) (ε : (𝓞 K)ˣ) (a : 𝓞 K) :
    w563351 c ((ε : 𝓞 K) * a) = w194233 c.w340140 ((ε : 𝓞 K) : K) * w563351 c a := by
  have he : (ε : 𝓞 K) ≠ 0 := Units.ne_zero ε
  by_cases ha : a = 0
  · subst ha
    simp only [w563351, mul_zero, ite_true]
    split_ifs with h
    · have h1 := w026282 c h he
      rw [Ideal.span_singleton_eq_top.mpr ε.isUnit, c.map_top] at h1
      rw [← h1, mul_one]
    · simp
  · have w284325 : (ε : 𝓞 K) * a ≠ 0 := mul_ne_zero he ha
    simp only [w563351, if_neg ha, if_neg w284325]
    rw [Ideal.span_singleton_mul_left_unit ε.isUnit a]
    have : (((ε : 𝓞 K) * a : 𝓞 K) : K) = ((ε : 𝓞 K) : K) * (a : K) := by push_cast; rfl
    rw [this, w267353 _ (w363675 he) (w363675 ha)]
    ring

open Classical in
theorem w223954 (c : w043154 K) (a : 𝓞 K) : ‖w563351 c a‖ ≤ 1 := by
  unfold w563351
  split_ifs with h1 h2
  · simp
  · simp
  · rw [norm_mul, w164945 _ (w363675 h1), mul_one]
    exact c.norm_le_one _

open Ideal Classical in
theorem w609647 (c : w043154 K) {a : 𝓞 K} (ha : a ≠ 0) :
    c.toFun (span {a}) = w563351 c a * w194233 c.w340140 (a : K) := by
  simp only [w563351, if_neg ha]
  rw [mul_assoc, w332677 _ (w363675 ha), mul_one]

end w838313

end v648205
