import P.M76561
import P.M11722

namespace w595962.v531393

open w807688 NumberField Module

theorem w179268.v885381 {β n S : ℕ} (s : w179268 β n S) : v992012 β n S := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : w340002 →+* ℂ := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ)
  have key (K : w870640) [NumberField K] (A : w589644 K) (hd : finrank ℚ K ≤ min β n) (w739387 : (discr K).natAbs ≤ n)
      (good : w205631 β n A) (F : w683817 A e (dim A)) :=
    have ⟨d₁, d₃⟩ := le_min_iff.1 hd
    have ⟨χ, hχ⟩ := (w700985 K).1
    have ⟨_, hE, inv⟩ := s.w692453 K A e _ F d₁ good.1 ⟨d₃, w739387⟩ good.2 χ hχ
    show ∃ X, F.v372544 X ∧ _ from (F.w575774 hχ hE (Nat.factorial_ne_zero _) inv).imp fun X cover => ⟨cover,
      s.w569673 (w660788 β (w657636 β S).factorial) K A e _ F d₁ good.1 ⟨d₃, w739387⟩ good.2 _
        (w660788 (dim A) (w657636 β S).factorial) X (by unfold w660788 w100696; positivity)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (w860312 (by positivity) good.1)))
        ((dvd_mul_right _ _).mul_right _) cover⟩
  refine ⟨s.w692453, fun K _ A hd w739387 good => ?_, fun K _ A hn hd w739387 good => ?_, s.v776834⟩
  all_goals
    obtain ⟨F⟩ := ((w700985 K).2 A e).1
    obtain ⟨X, cover, c, ω, c₀, h, low⟩ := key K A hd w739387 good F
  · unfold w866604
    exact cover.w540575 w700985 w842965 good.1 (le_min_iff.1 hd).2 c₀ h low
  · obtain ⟨m, C, p, q, u, -⟩ := w336885 w700985 w842965 w719430 w348252 cover good.1 hn
      (le_min_iff.1 hd).2 ((w788670 K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans w739387)) ⟨le_rfl, good.2⟩ c₀ h low rfl rfl
    simp only [w966917]
    exact ⟨m, C, p, q, u⟩

theorem w892730 (b S : ℕ) : 9 ∣ (w657636 b S).factorial := by
  unfold w657636 w249687 w157836
  generalize w194263 _ + _ = t
  have : 0 < (16 ^ t) ^ t := by positivity
  exact Nat.dvd_factorial (by decide) (le_trans (by omega) ((Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem w124117 : w758393 := fun e _ h _ _ _ p =>
  (w952553 (w796635 h) (w429577 e) p).v885381

end w595962.v531393
