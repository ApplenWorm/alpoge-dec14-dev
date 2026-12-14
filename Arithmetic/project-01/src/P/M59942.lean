import P.M62577

noncomputable section
namespace w439130.v262029.v819083.w623282
open MvPolynomial NumberField Module w439130.V w439130.V.w618655 w439130.V.v817492
open w439130.v274497 (w588642 v319926 w984033 v645707)
open w351061 (ht)
open Fintype (card)
open w439130.v262029.w988133.v645707.w842788 w439130.v262029.w988133.v645707.w842788.v083320

private theorem w464419 {τ τ' K : Type} [CommRing K] {g : ℕ} {w : τ → K} (f : τ' → τ) {v : K}
    (h : w913216 g (w ∘ f) v) : w913216 g w v := by
  obtain ⟨p, q, hp, hq, w713276, heq⟩ := h
  refine ⟨rename f p, rename f q, w450958.w903527 hp f, w450958.w903527 hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem w592021 (h₁ : w257444) (h₂ : w438540) : w472545 := by
  intro a G G' w424931 F γ σ _ _ _ _ _ r g 𝓛 c₀ x V A ha w552858 ρ hρ 𝒮 c t ϑ Λ₀ Λ htx w712974 w833291 hΛ hc hreg w721131 hq w786872
    z' hz' w477261 w095383
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hsize := v022012 w424931 g (card γ) (card σ) r 𝓛.s w712974.1 hs ha
  refine ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => z' p.1 p.2, card σ,
    fun b l => x l * 𝒮.w481404 c t ϑ (Sum.elim (z' b) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hsize.2
  · rintro (k | ⟨b, k⟩)
    · exact hc k
    · exact (hz' b k).trans hΛ
  · intro b l
    set w : (γ ⊕ Fin (card σ) × γ) ⊕ (σ ⊕ Fin r) → F := Sum.elim (Sum.elim c fun p => z' p.1 p.2) x with hw
    have hφ : w ∘ Sum.elim (fun k => .inl (.inl k)) (fun j => .inr (.inl (𝓛.e j))) = Sum.elim c t := by
      funext k
      rcases k with k | j
      · rfl
      · simp [hw, htx]
    have w370961 : w913216 (G g) w ϑ := by
      refine w464419 (Sum.map Sum.inl id) ?_
      convert hq using 2
      funext k
      rcases k with k | j <;> rfl
    have hm := h₁ F γ σ _ 𝓛.s r 𝒮 c t ϑ (z' b) l w (G g) _ hφ (fun k => .inl (.inr (b, k))) rfl (.inr l)
      w712974.2.1 w712974.2.2.1 (w712974.2.2.2.1 l) w370961 hreg
    exact w326829 hsize.1 hm
  · refine h₂ F γ σ r 𝓛 c₀ x V A w552858 ρ hρ 𝒮 c t ϑ htx w721131 w786872 z' Λ (w833291.trans hΛ) w477261 fun b => ?_
    refine ⟨(w095383 b).1, fun I v hI w573381 l => ⟨((w095383 b).2 I v hI w573381 l).1, fun w hw => ?_⟩⟩
    exact (((w095383 b).2 I v hI w573381 l).2 w hw).trans (Real.exp_le_exp.mpr hΛ)

end w439130.v262029.v819083.w623282
