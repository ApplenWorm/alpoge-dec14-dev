module
public import P.M13684

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

private lemma w273033 (hθ : w277865) {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) {L : Type} [Field L] {i : L →+* ℂ}
    {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (w935068 g M) L →ₐ[L] F}
    (hρ : w099430 L i τ M F ρ) (d : w935068 g M) : ρ (X d) ≠ 0 := by
  intro h
  have hmem : X d ∈ w798904 L i τ M := hρ ▸ RingHom.mem_ker.mpr h
  obtain ⟨z, hz⟩ := hθ g M τ hτ d
  have w579418 := RingHom.mem_ker.mp hmem
  rw [eval₂Hom_X'] at w579418
  exact hz (congrFun w579418 z)

theorem w520255 : w056412 := by
  intro hθ g M hM τ hτ L _ i F _ _ ρ hρ c h
  have w107972 := congrArg Subtype.val h
  change ρ (X c) / ρ (X (w450659 hM)) = 0 at w107972
  rcases div_eq_zero_iff.mp w107972 with hc | h0
  · exact w273033 hθ hτ hρ c hc
  · exact w273033 hθ hτ hρ _ h0

end w439130.w611278
