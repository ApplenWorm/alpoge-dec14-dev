import P.M06603

noncomputable section
namespace w439130.v861911
open NumberField Height MvPolynomial Module w313156

namespace w990257

theorem w418972 {F σ ι : Type} [Field F] [Fintype σ] [DecidableEq σ] (x : ι → F) (v : σ → ι → F)
    (I J : σ → ι) : w544777 (∅ : Set ι) x v I J = (Matrix.of fun s t => v s (I t)).det := by
  simp [w544777]

theorem w808343 {F : Type} [Field F] [NumberField F] {ι B : Type} (β : ι → B) (x : ι → F) :
    w743146 β (∅ : Set ι) x = 0 := by
  simp [w743146]

end w990257

open w990257 in
theorem w024884 : w990257 := by
  intro e C h n σ ν L _ _ _ _ _ _ β ρ Λ hΛ hcard w740289 F _ _ x v _ _ w579418 w557112 w573381 w637352
  obtain rfl : Λ = ∅ := hΛ.resolve_left id
  rcases h n σ ν L β ρ hcard w740289 F x v w579418 w557112 w573381 w637352 with hH | hle
  · exact Or.inl hH
  · right
    simp only [w418972, w808343]
    refine le_trans (logHeight_comp_le
      (fun p : {p : (σ → σ ⊕ ν) × (σ → σ ⊕ ν) // β ∘ p.1 = β ∘ .inl ∧ β ∘ p.2 = β ∘ .inl} =>
        (⟨p.1.1, p.2.1⟩ : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl}))
      (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det)) ?_
    have hC : (C n (finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
        C n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F) := by ring
    linarith

end w439130.v861911
