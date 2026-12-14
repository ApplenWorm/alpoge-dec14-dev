module
public import P.M84706
public import P.M72827
public import P.M90532
public import P.M99292
public import P.M02187

@[expose] public section

noncomputable section

namespace w439130.w611278

theorem w438354 (hD : w631651) (hT : w417181)
    (hG : w643512) (w513829 : w343945) (hK : w285403)
    (hO : w195963) (hAn : w944295) (w418712 : w796956)
    (w016013 : w313331) : w695167 := by
  refine hO hAn w418712 fun g => ?_
  obtain ⟨M₁, hM₁, h₁⟩ := hG hD hT g
  obtain ⟨M₂, hM₂, h₂⟩ := w016013 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, fun M hM hd τ hτ b z₀ => ?_⟩
  obtain ⟨I, hI⟩ := h₂ M hM ((Dvd.intro_left M₁ rfl).trans hd) τ hτ b z₀ z₀.2
  exact hK hAn g M τ hτ b z₀
    (w513829 hAn g M τ hτ b z₀ I hI (h₁ M hM ((Dvd.intro M₂ rfl).trans hd) τ hτ b z₀ I hI))

theorem w935165 (w522713 : w856870)
    (w316529 : w256312) (hL : w402679)
    (hAlg : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      w031275 g M hM) :
    w646495 ∧ w149253 :=
  ⟨w522713 hL w598973 w734905 w338888 hAlg,
    w316529 hL w598973 w734905 w338888 hAlg⟩

end w439130.w611278
