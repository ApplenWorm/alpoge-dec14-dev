module
public import P.M61427
public import P.M19468

@[expose] public section

open w387988 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace w461327.w926895
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem w845403 (X Y : w892617 p) : w624301 X Y = (X + Y).det - X.det - Y.det := by
  simp only [w624301, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Matrix.add_apply]
  ring

theorem v316743 (X Y : w892617 p) : w624301 X Y = w624301 Y X := by
  rw [w845403, w845403, add_comm]; ring

theorem v270690 (X X' Y : w892617 p) : w624301 (X + X') Y = w624301 X Y + w624301 X' Y := by
  simp [w624301, add_mul]

theorem w478273 (U : Sub p) (X : w892617 p) : w280460 U (-X) ↔ w280460 U X := by
  simp [w280460, w624301]

theorem w545822 (U : Sub p) (Y : w892617 p) :
    ∑ X, (if X ∈ U then ZMod.stdAddChar (-w624301 X Y) else 0) =
      if w280460 U Y then (p : ℂ) ^ finrank (ZMod p) U else 0 := by
  split_ifs with h
  · have e : ∀ X, (if X ∈ U then ZMod.stdAddChar (-w624301 X Y) else 0) = if X ∈ U then (1 : ℂ) else 0 := by
      intro X
      split_ifs with hX
      · rw [v316743, h X hX]; simp
      · rfl
    simp only [e, Finset.sum_boole]
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := U)
    rw [Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact_mod_cast h1
  · simp only [w280460, not_forall] at h
    obtain ⟨Z, w512847, w713276⟩ := h
    have h1 : ZMod.stdAddChar (-w624301 Z Y) ≠ 1 := by
      intro h
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h
      exact w713276 (by rw [v316743]; exact neg_eq_zero.1 (ZMod.injective_stdAddChar h))
    have h2 := Equiv.sum_comp (Equiv.addLeft Z)
      fun X => (if X ∈ U then ZMod.stdAddChar (-w624301 X Y) else 0)
    simp only [Equiv.coe_addLeft, U.add_mem_iff_right w512847, v270690, neg_add, AddChar.map_add_eq_mul,
      ← mul_ite_zero, ← Finset.mul_sum] at h2
    by_contra h3
    exact h1 (mul_right_cancel₀ h3 (h2.trans (one_mul _).symm))

def v749107 (t : ℝ) (ht : 0 < t) : ℍ := UpperHalfPlane.mk (Complex.I * t) (by simpa using ht)

theorem w082206 (t : ℝ) (ht : 0 < t) : (v749107 t ht : ℂ) ^ 2 = -((t ^ 2 : ℝ) : ℂ) := by
  simp [v749107, mul_pow]

omit [Fact p.Prime] in
theorem w987723 (t : ℝ) (ht : 0 < t) (m : ℕ) :
    Function.Periodic.qParam p (v749107 t ht) ^ m = ((exp (-2 * π * m * t / p) : ℝ) : ℂ) := by
  rw [Function.Periodic.qParam, Complex.ofReal_exp, ← Complex.exp_nat_mul]
  congr 1
  simp only [v749107, UpperHalfPlane.coe_mk]
  push_cast
  linear_combination (2 * π * m * t / p : ℂ) * Complex.I_sq

theorem w406851 (t : ℝ) (ht : 0 < t) : ModularGroup.S • v749107 t ht = v749107 t⁻¹ (inv_pos.2 ht) := by
  rw [UpperHalfPlane.modular_S_smul]
  ext1
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [v749107, UpperHalfPlane.coe_mk]
  push_cast
  apply inv_eq_of_mul_eq_one_right
  field_simp
  simp

def w354588 (y m : ℕ) : ℝ := exp (-2 * π * m / √y)
def w821038 (p i y m : ℕ) : ℝ := y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2)

theorem v748800 {G : w892617 p → ℍ → ℂ} {g : ℕ → w892617 p → ℂ} (hG : w427299 G g) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    ∃ s, HasSum (fun m => (w354588 y m : ℂ) * ∑ X, if X ∈ U then g m X else 0) s ∧
      HasSum (fun m => (w821038 p i y m : ℂ) * ∑ X, if w280460 U X then g m X else 0) (-s) := by
  obtain ⟨w354342, -, hS⟩ := hG
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have hs : 0 < √(y : ℝ) := sqrt_pos.2 hy0
  have ht : 0 < √(y : ℝ) / p := by positivity
  have key : ∀ (S : w892617 p → Prop) t (ht : 0 < t), HasSum
      (fun m : ℕ => ((exp (-2 * π * m * t / p) : ℝ) : ℂ) * ∑ X, if S X then g m X else 0)
      (∑ X, if S X then G X (v749107 t ht) else 0) := fun S t ht => by
    simp only [Finset.mul_sum]
    refine hasSum_sum fun X _ => ?_
    split_ifs
    · have h := (w354342 X).2 (v749107 t ht)
      simp only [pow_zero, one_mul, w987723] at h
      simpa only [mul_comm] using h
    · simp [hasSum_zero]
  refine ⟨_, by
    convert key (· ∈ U) _ (inv_pos.2 ht) using 4 with m
    unfold w354588
    congr 1
    field_simp, ?_⟩
  have h := (key (w280460 U) _ ht).mul_left ((y / p ^ (4 - i) : ℝ) : ℂ)
  convert h using 1
  · funext m
    rw [← mul_assoc, ← Complex.ofReal_mul]
    unfold w821038
    congr 4
    field_simp
  · have hX : ∀ X, (if X ∈ U then G X (v749107 _ (inv_pos.2 ht)) else 0) = (v749107 _ ht : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ *
        ∑ Y, (if X ∈ U then ZMod.stdAddChar (-w624301 X Y) else 0) * G Y (v749107 _ ht)) := fun X => by
      rw [← w406851 _ ht, hS]
      split_ifs <;> simp
    simp only [hX]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.sum_mul, w545822, hU]
    simp only [w082206, div_pow, sq_sqrt hy0.le, ite_mul, zero_mul, ← mul_ite_zero, ← Finset.mul_sum]
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have e : (p : ℂ) ^ 4 = p ^ i * p ^ (4 - i) := by rw [← pow_add]; congr 1; omega
    generalize (∑ X : w892617 p, if w280460 U X then G X (v749107 _ ht) else 0) = z
    push_cast
    field_simp
    rw [e]; ring

end
end w461327.w926895
