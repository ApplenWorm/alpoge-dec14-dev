import P.M97857
import P.M34191

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w856862 : w935471 := by
  intro sp w097175 _ n F K _ _ _ _ _ _ C g n₀ n₁ N L X s b e hf hex
  have hx (γ : w687479 ≃ₐ[F] w687479) : C.ρ γ X.x = X.x := by
    obtain ⟨j, l, l', -, -, h⟩ := hf.x
    simp [h, C.fix]
  have key (γ : w687479 ≃ₐ[F] w687479) : (∀ i, ∃ j, γ (b i) = b j) ∧ ∀ w ∈ v673867 n₀ n₁, ∀ j, C.ρ γ (e w j) = e w j := by
    have hl := (sp.extend w687479 K).2 (γ : w687479 →+* w687479) (C.ρ γ) (C.w144029 γ)
    obtain ⟨σ, hσ⟩ := sp.w683356 _ _ w687479 K w687479 _ _ _ hl
    have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X.x = C.ρ γ X.x := .of_forall fun _ => (hx γ).symm
    refine ⟨fun i => ?_, fun w hw a => ?_⟩
    · obtain ⟨_, h⟩ := ((sp.w064923 _ _ w687479 K w687479 _ _ _ hl X (fun _ => X) σ hX hσ s b).2 hex).exists
      obtain ⟨m, h⟩ | ⟨y, h1, h2, h3⟩ := h i
      · have h' : γ (b i) = γ m := by rw [map_natCast]; exact h
        exact ⟨i, by rw [γ.injective h', map_natCast]⟩
      · obtain ⟨j, hj⟩ := hf.branch.w444202 y h1 h2
        exact ⟨j, (hj.trans h3).symm⟩
    · obtain ⟨h1, J, h2, h3⟩ := hf.basis w hw
      obtain ⟨_, h4⟩ := ((sp.w382262 _ _ w687479 K w687479 _ _ _ hl X (fun _ => X) σ hX hσ w).1 _ (v359387.v509008 h1 a)).exists
      refine ((w097175 w687479 K X s b hf.branch C.z w _ _ h1).2 J (fun j => (h2 j).2) (w285045 h3)).2.2 _ h4 _
        (v359387.v509008 h1 a) fun j => ?_
      obtain ⟨_, h5⟩ := ((sp.w084097 _ _ w687479 K w687479 _ _ _ hl X (fun _ => X) σ hX hσ).2.1 C.z (J j) (e w a)).exists
      simp only [C.fix] at h5
      refine h5.trans ?_
      rw [h3]
      split_ifs <;> simp
  exact ⟨fun γ => (key γ).1, fun γ _ => hx γ, fun w hw j γ _ => (key γ).2 w hw j⟩

end w439130.w893729.v999155
