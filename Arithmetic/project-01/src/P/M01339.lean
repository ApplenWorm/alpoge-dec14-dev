import P.M83294
import P.M43923

namespace w595962

open w242173.K Matrix Complex w439130.w611278 w277889

theorem w789484 : w465867 := by
  intro g
  obtain ⟨N, hN⟩ := w051376 g one_pos
  refine ⟨4 * (N + w493923 g + 1), by positivity, fun M hM hd => ?_⟩
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have le := Nat.le_of_dvd hM hd
  have hL : w493923 g ≤ M := by omega
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_⟩
  · by_cases h : ∀ i, ¬ (f i).isRight
    · exact ⟨Polynomial.X, Polynomial.monic_X, fun P _ => by simp [w195093 h]⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact w927093 hL h₄ f id (by omega) (Finset.card_ne_zero.2 ⟨i, by simpa using hi⟩) rfl
        fun s c d P Q k => by rw [mul_add 4, ← mul_assoc 4 2]; exact k.w982834 f
  · exact w927093 hL h₄ (fun i => .inr (f i)) (fun t => .inl (t.elim (.inl true) .inr)) (k := 2)
      (m := g + 1) (by omega) (by omega) (by simp) fun s c d P Q k => k.v288850 f
  · obtain ⟨S, _, X, h₁, -, s, n, hn, h₂⟩ :=
      hN M (by omega) (even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄))
    rcases Set.eq_empty_or_nonempty {τ : Matrix (Fin g) (Fin g) ℂ | w137641 τ} with e | ⟨Ω, h₀⟩
    · exact ⟨1, Polynomial.monic_one, fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
    obtain ⟨χ, hχ, ne⟩ := w501563 w814561 w359012 hM.ne' h₄ h₀
    obtain ⟨ξ, hξ, e, -⟩ := h₂ Ω h₀
    refine w135217.w186470 hn four_ne_zero ((X.w091992 (by unfold w277345; omega) (h₁ χ hχ)
      (by positivity) s ⟨ξ, hξ, fun c => ?_⟩ f).transfer MvPolynomial.X fun ⟨τ, c⟩ hτ => ?_)
    · rw [e, w360781 h₀.1]
      exact mul_ne_zero (exp_ne_zero _) (ne c)
    · obtain ⟨ξ, hξ, e, e'⟩ := h₂ τ hτ
      exact ⟨(ξ, c), hξ, by simp only [e']; ring, fun i => by simp only [e, MvPolynomial.aeval_X]⟩

end w595962
