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
  simp only [w049739, Pi.add_apply, add_mul, sum_add_distrib, ZMod.val_add, ← pow_add]
  rw [← neg_one_pow_eq_pow_mod_two]
lemma w772122 (x y : v188849 n) : w049739 K n x y = w049739 K n y x := by
  simp only [w049739, mul_comm]
lemma w512891 (x y y' : v188849 n) : w049739 K n x (y + y') = w049739 K n x y * w049739 K n x y' := by
  rw [w772122, w367174, w772122 y, w772122 y']
lemma w505103 (x y : v188849 n) : ∃ b, w049739 K n x y = v458770 K b := by
  rcases neg_one_pow_eq_or K (∑ i, x i * y i).val with h | h
  exacts [⟨true, h⟩, ⟨false, h⟩]
lemma w754693 (x y : v188849 n) : w049739 K n x y * w049739 K n x y = 1 := by
  simp only [w049739, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩
lemma w879925 (h2 : (2:K) ≠ 0) (x y : v188849 n) :
    ∑ t, (2 ^ n)⁻¹ * w049739 K n x t * w049739 K n t y = v777704 (x = y) := by
  simp only [mul_assoc, w772122 _ y, ← w367174, ← mul_sum]
  by_cases hxy : x = y
  · subst hxy
    simp [w367174, w754693, Fintype.card_fun, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  have he : w049739 K n (x + y) (Pi.single i 1) = -1 := by
    simp [w049739, Pi.single_apply, ZMod.val_one,
      (by decide : ∀ a b : ZMod 2, a ≠ b → a + b = 1) _ _ hi]
  have hS := Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : v188849 n)) (w049739 K n (x + y))
  simp only [Equiv.coe_addRight, w512891, he, mul_neg_one, sum_neg_distrib] at hS
  have : (2:K) * ∑ t, w049739 K n (x + y) t = 0 := by linear_combination -hS
  simp [(mul_eq_zero.mp this).resolve_left h2, v777704, hxy]

end w552359
