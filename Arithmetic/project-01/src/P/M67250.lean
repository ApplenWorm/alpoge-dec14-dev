module
public import P.M84517

@[expose] public section

namespace w439130.w611278

open Matrix

theorem w432226 : w467918 := by
  intro hB hE w922230 hInj w513829 g
  obtain ⟨K, hK, w745764⟩ := hE g
  refine ⟨K, hK, fun M hM w157548 τ τ' hτ hτ' w031074 => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ w157548
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ w157548
  have w537724 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 w031074
  obtain ⟨R, b, hF'⟩ := w922230 g τ τ' hτ hτ' (w745764 M hM hKM τ τ' hτ hτ' w537724)
  have w833458 : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ w030968 τ M p q + b =
      w030968 τ' M p q + ((2 : ℕ) : ℂ) • w778996 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (w030968 τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := w537724 p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact w513829 g M τ τ' R b hM h2 hτ hτ' hF' w833458

end w439130.w611278
