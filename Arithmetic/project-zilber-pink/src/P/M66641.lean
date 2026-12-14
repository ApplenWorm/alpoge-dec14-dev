import P.M77903
import P.M04426
import P.M54464

set_option autoImplicit false
namespace w399838.v999912.w615762

theorem w951835 (w375114 : w675701) : w024631 := fun s ζ R a n q m f G G' T κ hR hm hN hA hM hS hκ hΓ => by
  have h := w948729 (a := a) id Function.injective_id
  have r : 16 ≤ R := le_trans (by norm_num) hR
  have ha := hM.dim.1
  have hB : 16 * R ≤ A 3 R := by
    have h1 := w560602 ((w920401.A.w356135.2.2 0 0 R 0).2.2 r)
    have h2 : A 1 R ≤ A 3 R := ack_mono_right 6 ((lt_ack_right 6 R).trans (lt_ack_right 6 _)).le
    refine le_trans ?_ (h1.trans h2)
    rw [pow_succ]
    exact Nat.mul_le_mul_right R (r.trans (Nat.le_self_pow (by norm_num) R))
  have cd : Fintype.card (Fin a ⊕ Fin a) = a + a := by simp
  obtain ⟨L, -, w079641, w166225, w285968, w924829⟩ := v537254 w299695.w933413.w196227 w299695.w933413.w354946 w299695.w933413.w638166 w375114
    (h.up (fun _ => id) (by omega) (w299695.w061498.w080211 h.w853816 (by omega)))
    (w299695.w933413.w001675 _ _ (A 3 R) (by omega) (by rw [w372478, cd]; omega)
      (((w920401.A.w356135.1 _ _ _ 0).2.2.2.2.2.2.1 (w070446 id).1).2.1 _ (by omega))) le_rfl hR hm hN hA hM hS hκ hΓ
  obtain ⟨K, hK⟩ := w299695.w933413.w305216 _ L 14 _ (by omega) (by norm_num) w079641 (w461929 w166225 (by norm_num))
  exact ⟨_, inferInstance, inferInstance, L, K, v138830 id, by omega, hK, h.w464246.continuous, w591699, h.w510753,
    fun i => i.rec w285968 fun p => w924829 p.1 p.2⟩

end w399838.v999912.w615762
