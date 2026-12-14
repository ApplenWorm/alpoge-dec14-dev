module
public import P.M73884

@[expose] public section

noncomputable section
namespace w439130.V.v651840
open Polynomial

variable {M Γ₀ : Type*} [Field M] [LinearOrderedCommMonoidWithZero Γ₀]

theorem w160095 (v : Valuation M Γ₀) (P : M[X]) (a x : M) (b c : Γ₀)
    (hP : ∀ j, v (P.coeff j * x ^ j) ≤ c) (hx : v x ≤ b) (ha : v a ≤ b) (j : ℕ) :
    v (((X - C a) * P).coeff j * x ^ j) ≤ b * c := by
  cases j with
  | zero =>
    have h0 := hP 0
    simp only [pow_zero, mul_one] at h0 ⊢
    rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, Valuation.map_neg, Valuation.map_mul]
    exact mul_le_mul' ha h0
  | succ j =>
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, sub_mul]
    refine le_trans (Valuation.map_sub v _ _) (max_le ?_ ?_)
    · have e : P.coeff j * x ^ (j + 1) = x * (P.coeff j * x ^ j) := by ring
      rw [e, Valuation.map_mul]
      exact mul_le_mul' hx (hP j)
    · have e : a * P.coeff (j + 1) * x ^ (j + 1) = a * (P.coeff (j + 1) * x ^ (j + 1)) := by ring
      rw [e, Valuation.map_mul]
      exact mul_le_mul' ha (hP (j + 1))

theorem w070962 (v : Valuation M Γ₀) (x : M) (R : Multiset M)
    (hR : ∀ y ∈ R, v x ≤ v (x - y)) :
    ∀ j, v ((R.map fun y => X - C y).prod.coeff j * x ^ j) ≤ v (R.map fun y => x - y).prod := by
  induction R using Multiset.induction_on with
  | empty => intro j; cases j <;> simp [coeff_one]
  | cons a s ih =>
    have hs : ∀ y ∈ s, v x ≤ v (x - y) := fun y hy => hR y (Multiset.mem_cons_of_mem hy)
    have hxa : v x ≤ v (x - a) := hR a (Multiset.mem_cons_self a s)
    have ha : v a ≤ v (x - a) :=
      calc v a = v (x - (x - a)) := by rw [sub_sub_cancel]
        _ ≤ max (v x) (v (x - a)) := Valuation.map_sub v _ _
        _ = v (x - a) := max_eq_right hxa
    intro j
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, Valuation.map_mul v (x - a)]
    exact w160095 v _ a x _ _ (ih hs) hxa ha j

theorem w810044 : w691154 := by
  intro M _ O x R hR j
  rw [Valuation.map_mul O.valuation x]
  exact w160095 O.valuation _ x x _ _
    (w070962 O.valuation x R hR) le_rfl le_rfl j

end w439130.V.v651840
