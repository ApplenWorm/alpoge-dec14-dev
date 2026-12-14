import P.M91223

noncomputable section
namespace w439130.V.w121505.w416015.w139989
theorem w150837 : w527279 := by
  intro w064394 F₀ F _ _ _ _ 𝒢 𝒢' ε X L hsurj hX
  have w736018 : 𝒢'.v810589 X L 𝒢'.D := ((w064394 F 𝒢' 0 X L).2.1 hX).1
  have hinj : Function.Injective (Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e) := by
    rintro (a | a) (b | b) h
    · exact a.elim0
    · exact a.elim0
    · exact b.elim0
    · exact congrArg Sum.inr (ε.e.injective h)
  have w990265 : (Sum.elim (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)) =
      𝒢'.D ∘ Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e := by
    funext a
    rcases a with a | a
    · exact a.elim0
    · rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [w990265]
    exact w736018.1.comp _ hinj
  · rintro (a | a) i
    · exact a.elim0
    · exact w736018.2 (ε.e a) i
  · have h := Fintype.card_of_bijective (⟨ε.e.injective, hsurj⟩ : Function.Bijective ε.e)
    simpa using h

end w439130.V.w121505.w416015.w139989
