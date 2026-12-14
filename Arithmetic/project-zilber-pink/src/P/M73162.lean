import P.M49751
import P.M02019
import P.M89270
import P.M19083

set_option autoImplicit false
namespace w399838.w930260.w844347
theorem w849025 (k R : ℕ) : w299695.E k R ≤ w399838.A k R := by
  have t : ∀ x j, w299695.w731930 j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [w299695.w835149, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [w299695.w781078, w399838.w693945.w160126]
    refine ((t _ _).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 _))).trans (ack_mono_right 6 i)
    rw [ack_succ_succ 4]
    exact ack_mono_right 4 (le_trans (show _ ≤ ack 2 (w299695.E k R) by rw [ack_two]; omega) (ack_mono_left _ (by norm_num : 2 ≤ 5)))
variable [Sc] {c x : ℝ} {k R : ℕ}
omit [Sc] in
theorem lo (h : 0 < x) (l : x⁻¹ ≤ w299695.E k R) : (w856118 x).p (A k R) := (abs_of_pos (inv_pos.2 h)).trans_le (l.trans (Nat.cast_le.2 (w849025 k R)))
theorem w886459 (o : w810138.w005260) (g : ℕ) (h : 0 < c) : w213904 ((w943200 g).v873474 (w856118 c)) 4 w856118 (w236842 fun _ : True => o g c h) :=
  .w095575 (j := 2) (o g c h) fun R b s => (w810138.w614009 g c h R b s.1 ((le_abs_self _).trans s.2)).imp fun _ t => ⟨lo t.2.1 t.1, t.2⟩
theorem v873229 (o : w810138.v532899) (g : ℕ) (h : 0 < c) : w213904 ((w943200 (g + g)).v873474 (w856118 c)) 3 w856118 (w236842 fun _ : True => o (w810138.w613553 g) c h) :=
  .w095575 (j := 1) (o _ c h) fun R b s => (w810138.w389975 (w810138.w613553 g) c h R b (le_trans (by simp) s.1) ((le_abs_self _).trans s.2)).imp
    fun _ t => ⟨lo t.2.1 t.1, t.2⟩
end w399838.w930260.w844347
