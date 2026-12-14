module
public import Q.M51274
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace w552359
open Finset

variable {K A B : Type} [Field K] {r s : ℝ} {F G : A → B → K}

def v458770 (K : Type) [Field K] (b : Bool) : K := if b then 1 else -1

variable {n : ℕ}
lemma w367174 (x x' y : v188849 n) : w049739 K n (x + x') y = w049739 K n x y * w049739 K n x' y := by
  have : ∀ a b : ZMod 2, (a + b).val % 2 = (a.val + b.val) % 2 := by decide
  simp only [w049739, Pi.add_apply, add_mul, sum_add_distrib]
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, this, ← neg_one_pow_eq_pow_mod_two]
lemma w772122 (x y : v188849 n) : w049739 K n x y = w049739 K n y x := by simp only [w049739, mul_comm]
lemma w512891 (x y y' : v188849 n) : w049739 K n x (y + y') = w049739 K n x y * w049739 K n x y' := by
  simp only [w772122 x, w367174]
lemma w505103 (x y : v188849 n) : ∃ b, w049739 K n x y = v458770 K b :=
  (neg_one_pow_eq_or K _).elim (⟨true, ·⟩) (⟨false, ·⟩)
lemma w754693 (x y : v188849 n) : w049739 K n x y * w049739 K n x y = 1 := by
  obtain ⟨b, h⟩ := w505103 (K := K) x y; cases b <;> simp [h, v458770]
lemma w879925 (h2 : (2:K) ≠ 0) (x y : v188849 n) :
    ∑ t, (2 ^ n)⁻¹ * w049739 K n x t * w049739 K n t y = v777704 (x = y) := by
  simp only [mul_assoc, ← mul_sum, w772122 _ y]
  by_cases h : x = y
  · simp [h, w754693, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have e : w049739 K n (x + y) (Pi.single i 1) = -1 := by
    have : ∀ a b : ZMod 2, a ≠ b → (a + b).val = 1 := by decide
    simp [w049739, Pi.single_apply, this _ _ hi]
  have := Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) fun t => w049739 K n (x + y) t
  simp only [Equiv.coe_addRight, w512891, e, ← sum_mul] at this
  simp only [← w367174, h, w864118]
  rw [(mul_eq_zero.1 (show 2 * ∑ t, w049739 K n (x + y) t = 0 by linear_combination -this)).resolve_left
    h2, mul_zero]

end w552359
