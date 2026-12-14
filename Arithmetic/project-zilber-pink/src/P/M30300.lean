import P.M79423
import P.M35370
import P.M39406

set_option autoImplicit false
noncomputable section
namespace w399838.B.w398112.Q
open Matrix w581521 w581521.L
open w299695 (w524132 E Le)

variable {B j R : ℕ} {q : ℚ}
theorem w212495 (h : w384056 B q) : w384056 B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem w641163 {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, w384056 B (f i)) : w384056 (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact w564385 (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : w524132 R) (l : Fintype.card κ ≤ R) (h : w023567 j R M)
include g l h
theorem w788569 : w276613 (j + 5) R M.det := by
  rw [det_apply]
  refine w276613.v078602 g (Fintype.card_perm (α := κ) ▸ (Le.v570375 l).v576702) fun σ => ?_
  have : w276613 (j + 2) R (∏ i, M (σ i) i) := ⟨_, w641163 _ fun i => (h _ i).v651521 g, Le.pow (fun _ => le_rfl) (.v570375 l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.v480196
theorem w004314 : w023567 (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine w023567.smul ((w788569 g l h).imp fun _ a => ⟨w212495 a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ w788569 g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [w276613.v122109, w276613.v947633 False w276613.v122109, h u v]
end
theorem v957874 : w581521.w011635.w361084 := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := v562041 A
  have m : ∀ j, w023567 j R (A.submatrix id f) := fun j x y => .v570375 (h _ _) le_rfl
  have t : ∀ j, w023567 j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => w276613.v791119 (k := 0) g (w023567.mul g (l.trans lb) (w023567.mul g (l.trans lb) (fun x y => w023567.v122109 x (f y))
    (w004314 g (l.trans lb) (w023567.mul g la (t 0) (m 0)))) (t _) x y)⟩
end w399838.B.w398112.Q
