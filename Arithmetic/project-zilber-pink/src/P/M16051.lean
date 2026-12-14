module
public import P.M21670

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex MvPolynomial

private theorem w231992 {g M k : ℕ}
    {G : MvPolynomial (w935068 g M) ℂ} (hG : G.IsHomogeneous k) :
    (rename (Sum.inl : w935068 g M → w935068 g M ⊕ Frame g M)
      G).IsWeightedHomogeneous (w098135 g M) k := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  have h := hG hu
  simp only [Finsupp.weight_apply, Pi.one_apply] at h
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • w098135 g M i)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  simpa [w098135] using h

private theorem w372028 {g M : ℕ} (G : MvPolynomial (w935068 g M) ℂ)
    (u : w935068 g M → ℂ) (v : Frame g M → ℂ) :
    aeval (Sum.elim u v) (rename Sum.inl G) = eval u G := by
  rw [aeval_rename]
  rfl

theorem w438650 : w525036 := by
  intro hV g M hM w646646 L hL
  obtain ⟨ρ, hρ⟩ := hV g M hM w646646 L hL
  refine ⟨ρ, fun k G hk hG hF τ hτ => ?_⟩
  have key := hρ k (rename Sum.inl G) hk (w231992 hG) (fun σ ζ hζ => by
    obtain ⟨a, ha, hs⟩ := hF σ ζ hζ
    exact ⟨a, ha, fun τ hτ => by rw [w372028]; exact hs τ hτ⟩) τ hτ
  rwa [w167748, w372028] at key

end w439130.w611278
