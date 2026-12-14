import P.M00159
import P.M47350

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.T
open Matrix Complex w810138
open w810138.w994896 hiding w871141 w093127 w684624
open W (w134706 v413262)
open W.w249835

theorem w560319 : w399838.B.w512818 := fun g M 𝒯 ⟨hM, _, _, _, _, _, _, _, _, _, b⟩ => by
  rw [← Fintype.card_perm]
  refine ⟨fun δ s τ hτ _ h => ?_, fun δ h => Subgroup.subset_closure fun τ hτ => ?_⟩
  · obtain ⟨π, ζ, w617143, -, w020316⟩ := b.mono δ
    obtain ⟨t, t2, w823203⟩ := w020316 _ hτ
    obtain ⟨i, hi⟩ := w693858 b hτ
    have k : ∀ k : ℕ, (s ^ (8 * M ^ 2)) ^ k * w814753 M τ ((π ^ k : Equiv.Perm _) i) ^ (8 * M ^ 2) =
        (t ^ (8 * M ^ 2)) ^ k * w814753 M τ i ^ (8 * M ^ 2) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have := congrArg (· ^ (8 * M ^ 2)) (w823203 ((π ^ k : Equiv.Perm _) i))
        simp only [h, Pi.smul_apply, smul_eq_mul, mul_pow, w617143, mul_one] at this
        rw [pow_succ' π, Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih, pow_succ' _ k, mul_assoc]
    have := k (Fintype.card (Equiv.Perm (w529675 g M)))
    rw [pow_card_eq_one, Equiv.Perm.one_apply, mul_left_inj' (pow_ne_zero _ hi)] at this
    rw [pow_mul', pow_mul, this, pow_mul _ (8 * M ^ 2), ← t2]
    ring
  · obtain ⟨κ, w450000, v⟩ := (w158508 w550940 w465531 δ hτ (w086589 w550940 (Or.inl h))).val
    refine ⟨κ⁻¹, inv_ne_zero w450000, funext fun c => ?_⟩
    obtain ⟨n, hn⟩ := w954241.w199050 h (w954241.w151872 c)
    have := v M _ (by positivity) dvd_rfl (w954241.w151872 c)
    rw [hn, show ((2 * M ^ 2 : ℕ) : ℤ) • n = ((2 * M : ℕ) : ℤ) • (M : ℤ) • n by rw [smul_smul]; congr 1; push_cast; ring,
      w954241.w579209 _ _ _ hM, ← w954241.w243383, ← w954241.w243383, w527224.v657442, smul_dotProduct, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hM.ne'), w158689, one_mul, RingEquiv.refl_apply] at this
    rw [Pi.smul_apply, this, smul_eq_mul, inv_mul_cancel_left₀ w450000]

end w581521.w926680.T
