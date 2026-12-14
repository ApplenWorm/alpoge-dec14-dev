module
public import P.M87273

@[expose] public section

noncomputable section
namespace w439130.V.w121505.v126221
open MvPolynomial w439130.V.w618655
open Fintype (card)

private theorem w830854 {ι κ : Type} (e : ι ≃ κ) {k Q : ℕ} {J : ℝ} {H : MvPolynomial ι ℤ}
    (h : w439130.v665907 k Q J H) : w439130.v665907 k Q J (rename e H) := by
  refine ⟨(totalDegree_rename_le _ _).trans h.1, fun d => ?_⟩
  have hd : d = Finsupp.mapDomain e (Finsupp.mapDomain e.symm d) := by
    rw [← Finsupp.mapDomain_comp, e.self_comp_symm, Finsupp.mapDomain_id]
  rw [hd, coeff_rename_mapDomain _ e.injective]
  exact h.2 _

theorem v524025 : v527048 := by
  classical
  intro w064394 w589554 w208568 𝒢 a X L A J τ _ ω hcard hA w845670
  obtain ⟨hsa, w073567, hL, hX, m, hm, hrel⟩ := w845670
  obtain ⟨U, X', L', m', w827978, w734074, w120359, ⟨ρ, hρ, het⟩, hm', w559697⟩ :=
    w208568 𝒢.s τ a X L A m J (𝒢.z.val ∘ 𝒢.T) ω hcard hA w073567 hL hX hm hrel
  have hX' : 2 ≤ X' := hX.trans w827978
  have w132578 : card (Fin 𝒢.s) + card τ ≤ 2 ^ a := by
    rw [Fintype.card_fin]; exact hcard.trans (Nat.lt_two_pow_self).le
  obtain ⟨𝒢', ε, c, e, hc, he, hT, -⟩ :=
    w589554 ℚ ℚ 𝒢 a X' L' (Fin 𝒢.s) τ 𝒢.T U ρ ω hsa (w073567.trans w734074) hX' w132578
      (fun k => ((w064394 ℚ 𝒢 a X' L').2.1 hX').2 k) hρ het
  have hs' : 𝒢'.s ≤ 𝒢.s + card τ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h
    rw [← h]
    exact Nat.add_le_add_left (Finset.card_le_univ U) _
  have w107972 : 𝒢'.z.val ∘ 𝒢'.T = Sum.elim (𝒢.z.val ∘ 𝒢.T) (ω ∘ Subtype.val) ∘ e.symm := by
    funext k
    obtain ⟨j, rfl⟩ := e.surjective k
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases j with i | u
    · rw [he, ε.coord, (ε.val _ (𝒢.mem i)).2]
      rfl
    · rw [hT]
      exact (hc u).2
  refine ⟨𝒢', ε, c, X', L' + w353121 a 1, w827978, w734074.trans (Nat.le_add_right _ _), w120359, hs',
    fun i => (hc i), fun k hk => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective k
    rcases j with i | u
    · exact absurd ⟨i, (he i).symm⟩ hk
    · exact ⟨u, (hT u).symm⟩
  · refine ⟨hs'.trans hcard, (w073567.trans w734074).trans (Nat.le_add_right _ _), by omega, hX', m', hm',
      fun H hH w472424 => ?_⟩
    rw [w107972, ← aeval_rename]
    exact w559697 _ ((rename_injective _ e.symm.injective).ne_iff.2 (by simpa using hH)) (w830854 e.symm w472424)

end w439130.V.w121505.v126221
