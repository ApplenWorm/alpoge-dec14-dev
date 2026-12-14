import P.M63091
import P.M37848

namespace w595962

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module w357067 w357067.w664428 w814108

open private w577414 w254733 from P.M37848

theorem w427315 {t : ℕ} {K : w807688.w870640} [NumberField K] (A : w807688.w589644 K)
    (ht : w807688.dim A + finrank ℚ K ≤ t) : ∃ (Γ : _) (X : w544855 (8 * w807688.dim A) 1 Γ), Γ.index ≠ 0 ∧
      Γ.index ≤ w826592 t ∧
        {P : w807688.w207321 A | IsOfFinAddOrder P ∧ ∀ s : w807688.v419327 K, s • P = P}.encard ≤ X.v144756.encard := by
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨_, _, X, π, k⟩ := w043553 (g := w807688.dim A) (w321856 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := w577414 (n := Fin (8 * w807688.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, w273849, -⟩ := w512005 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have w376869 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := w209888.w115726 w123946.v490912 (w321856 A) w376869
  obtain ⟨L, _, le₂, w468718, fix⟩ := w235671
    ((DistribMulAction.toAddMonoidEnd (v419327 K) (v790910.w207321 (w321856 A))).comp (w217432.v163401 le₁)) fin
    ((w123946.v490912 _ (w321856 A) _ w376869).2.le.trans (Nat.pow_le_pow_right w376869.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((w209888.w962414 fin).imp fun S k γ => k (w217432.v163401 le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.v452872 (le₁.trans le₂) fun γ => lift _ ⟨(fix (w217432.v163401 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, w502884, w512847⟩ := w254733 Y
  choose! a ha using k.w069986
  refine ⟨_, Z, w560821.1, w560821.2.trans (w468718.trans (Nat.mul_le_mul_left _ (w273849.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => w512847 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, w502884, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end w595962
