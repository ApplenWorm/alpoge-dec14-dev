module
public import P.M19553

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix w960567

private theorem w086562 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    w078386 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have w206190 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₂]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₁]
  have w209487 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₂]
  simp [w078386, w067932, w072645, w206190, h12, h21, w209487]

private theorem w486389 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (((⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 :=
  congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))

theorem w319391 : w869609 := by
  intro c M₁ hact w418967 w083319 w592256 g
  obtain ⟨hc, hτ⟩ := w418967 g
  refine ⟨by positivity, ?_⟩
  intro M hM hdvd τ w925897
  simp only at hdvd
  have h2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have hle : M₁ g (c g) ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    have := le_max_left (M₁ g (c g)) 1
    omega
  obtain ⟨γ, hγ, hr⟩ := hτ τ w925897
  obtain ⟨-, hs, hcomp⟩ := hact g γ hγ τ w925897
  obtain ⟨f, hf⟩ := w083319 g (c g) hc M hle _ hs hr
  set γ' : symplecticGroup (Fin g) ℤ :=
    (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ with hγ'
  have w208364 := w592256 g M h2 γ'.1 γ'.2 _ hs ⟨f, hf⟩
  rwa [← hcomp γ'.1 γ'.2, hγ', w486389, w086562] at w208364

end w439130.w611278
