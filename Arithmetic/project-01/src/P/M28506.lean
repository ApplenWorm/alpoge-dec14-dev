import P.M35505
set_option autoImplicit false

open CategoryTheory w249175.P.v261831 in
theorem w249175.P.tor (w661475 : w249175.w573538) (mod : w249175.v824674) (w670872 : w249175.w994896) (vr : w249175.w361501) (w090126 : w249175.w255795) (fin : w249175.w383877) (w074208 : w249175.w974965) : w249175.w804198 := by
  intro co ι T D _ _ _ k R β x ξ τ M w379032
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, c, θ, h, Λ, u, H, ϑ, f⟩ := w249175.P.w668725.v910903 mod w670872 vr w090126 M (IsAlgClosed.lift (R := ℚ) (S := w249175.Q) (M := ℂ)).toRingHom
  have d : A.dim ≤ R := w755921 ((fin _ _ _ _ _ _ _ _ _ f).2.ge.trans (w379032.2 2 two_pos))
  have t := (co R _ k ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ le_rfl d d).2.2.2.2.1.2
  simp only [isOfFinOrder_iff_pow_eq_one] at t
  have r : 2 ≤ R := by have := M.le; omega
  have a : ack 6 (R + 9) ≤ w249175.w731930 8 (ack 6 (w249175.w731930 9 R)) :=
    (ack_le_ack le_rfl ((Nat.add_le_add_left (by omega) R).trans (w661475.2.1 9 R))).trans ((Nat.le_add_right _ _).trans (w661475.2.1 8 _))
  exact ((v655071 (θ.toAddMonoidHom.comp (w249175.up A)) (θ.injective.comp (w074208 k A _ c).2.1) h).trans t).trans (Nat.cast_le.2
    (v952775 ((r.trans (Nat.le_add_right R 9)).trans (lt_ack_right 6 _).le) ((w661475.2.2.1 8 _ _ a).trans (w661475.2.2.2.2.2 6 R (by omega) r).2) Module.finrank_pos))
