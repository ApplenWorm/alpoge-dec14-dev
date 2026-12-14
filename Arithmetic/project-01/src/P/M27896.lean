import P.M25865
import P.M98608

namespace w595962

open Module NumberField w807688

theorem v665085.v084641 {β : ℕ → ℕ} (h : v665085 β) (r : ℕ) : ∃ H : ℕ → ℕ, Computable H ∧ (∀ n, r ≤ H n) ∧
    ∀ n, w418149 (β n) n fun {_ _ _ g} F => ∃ X : v748001 g (H n).factorial _ _, F.v372544 X := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => H n + r, w217432.w686899.add hH (.const r), fun _ => le_add_self, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨X, hX⟩ := h n K A e g F a b c d
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (Nat.le_add_right (H n) r)
  exact ⟨{ X with
    ne_zero := Nat.factorial_ne_zero _
    exponent := fun l => by rw [hq, mul_nsmul, map_nsmul, X.exponent, nsmul_zero] }, hX⟩

attribute [local irreducible] Computable in
theorem w298578 {β : ℕ → ℕ} (hβ : Computable β) (frames : w506796) (linear : v314152)
    (covers : v665085 β) (w569673 : w894579 β) (w122139 : w299474) (w595605 : w030554)
    (w341542 : w176208) : w154977 β := by
  obtain ⟨k, hk, w042391, covers⟩ := covers.v084641 6
  obtain ⟨B, hB, w569673⟩ := w569673
  have h₁ : Computable fun n => w660788 (β n) (k n).factorial := by
    unfold w660788 w100696
    fun_prop
  have h₂ : Computable fun n => B n (w660788 (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, w419404 (β n) n (k n).factorial
      (B n (w660788 (β n) (k n).factorial)) + n * B n (w660788 (β n) (k n).factorial) *
        (2 * w660788 (β n) (k n).factorial ^ 2) + B n (w660788 (β n) (k n).factorial) = D n :=
    ⟨_, w217432.w686899.add (w217432.w686899.add (w450516 hβ (by fun_prop) h₂) (w217432.w686899.mul (w217432.w686899.mul .id h₂)
      (w217432.w686899.mul (.const 2) (w217432.w686899.pow h₁ (.const 2))))) h₂, fun _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, 3 ^ (D n * D n) = H n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (H n * H n) ^ H n * 2 ^ H n * H n ^ H n + H n + ((k n).factorial + D n + D n), by fun_prop,
    fun K _ n A hn hd w739387 ⟨d₂, good⟩ => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) w739387
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : w340002 →+* ℂ := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := w569673 n (w660788 (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (w660788 (dim A) (k n).factorial) X (by unfold w660788 w100696; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (w860312 (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, p, q, r, -⟩ := w336885 frames linear w122139 w341542 cover d₂ hn hK.1
    ((w595605 K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans w739387))
    ⟨le_rfl, good⟩ c₀ h low (eq n) (eq' n)
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (w042391 n)), p, q, r⟩

end w595962
