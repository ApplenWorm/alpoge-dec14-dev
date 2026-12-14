module
public import P.M63776

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v518328

open Finset

private def w678114 {F Ξ : Type} [Field F] (w : AbsoluteValue F ℝ) {t : ℕ} (x : Ξ → F)
    (τ : Fin t → Ξ) : ℕ := by
  classical
  exact (univ.filter fun a => w (x (τ a)) = 1).card

private theorem w622806 {F Ξ : Type} [Field F] (w : AbsoluteValue F ℝ) {t : ℕ}
    (x : Ξ → F) (τ : Fin t → Ξ) (a : Fin t) (f : Ξ) (h1 : w (x f) = 1)
    (h2 : w (x (τ a)) ≠ 1) : w678114 w x (Function.update τ a f) = w678114 w x τ + 1 := by
  classical
  have w181343 : (univ.filter fun b => w (x (Function.update τ a f b)) = 1) =
      insert a (univ.filter fun b => w (x (τ b)) = 1) := by
    ext b
    by_cases hb : b = a
    · subst hb; simp [h1]
    · simp [hb]
  unfold w678114
  convert (congrArg Finset.card w181343).trans
    (Finset.card_insert_of_notMem (by simp [h2])) using 2

theorem w422903 : w638840 := by
  intro F Ξ _ _ w t x j hj
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ, j σ ≠ 0 := Function.ne_iff.1 hj
  obtain ⟨μ, -, hμ⟩ := exists_max_image univ (fun τ => w (j τ)) ⟨σ, mem_univ _⟩
  obtain ⟨τ, w438600, hτ⟩ := exists_max_image (univ.filter fun τ => w (j τ) = w (j μ))
    (w678114 w x) ⟨μ, by simp⟩
  have w394062 : w (j τ) = w (j μ) := (mem_filter.1 w438600).2
  refine ⟨τ, ?_, fun a f => ⟨?_, fun h1 h2 => ?_⟩⟩
  · intro h0
    have hle := hμ σ (mem_univ _)
    rw [← w394062, h0, map_zero] at hle
    exact absurd hle (not_le.2 (w.pos hσ))
  · rw [w394062]
    exact hμ _ (mem_univ _)
  · by_contra hlt
    replace hlt := not_lt.1 hlt
    have heq : w (j (Function.update τ a f)) = w (j μ) :=
      le_antisymm (hμ _ (mem_univ _)) (w394062 ▸ hlt)
    have hc := hτ (Function.update τ a f) (mem_filter.2 ⟨mem_univ _, heq⟩)
    rw [w622806 w x τ a f h1 h2] at hc
    omega

end w439130.V.w214750.v518328
