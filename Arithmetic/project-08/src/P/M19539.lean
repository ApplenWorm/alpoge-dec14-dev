import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

theorem w167943 : w398003 := by
  intro w143018 w819823 w186936 w178182 w188932 w388331 M Γ g g' hg hg'
  obtain ⟨c, hc, w093242, z, hz, -⟩ := Γ.w630204
  have hsep : w903725 M.F c.2 := (w186936 M c hc).2.1
  have hbij : Function.Bijective fun s : M.K => s • KaehlerDifferential.D M.F M.K c.2 :=
    (w143018 M.F M.K M.function.1).2.2 c.2 hsep
  obtain ⟨-, w333139⟩ := ((w819823 M.F M.K).1 g).mp hg
  have w442020 : FiniteDimensional M.F (w097822 M.F M.K) := ((w819823 M.F M.K).2 M.function).1
  obtain ⟨w811227, w977443⟩ := ((w819823 M.v760515 Γ.L).1 g').mp hg'
  have w457275 : FiniteDimensional M.v760515 (w097822 M.v760515 Γ.L) := ((w819823 M.v760515 Γ.L).2 w811227).1
  obtain ⟨-, -, -, -, hD, -⟩ := w188932 M Γ z c hc w093242 hz
  let φ : M.K →ₗ[M.F] Ω[M.K⁄M.F] :=
    { toFun := fun s => s • KaehlerDifferential.D M.F M.K c.2
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a s => by simp [smul_assoc] }
  let e : M.K ≃ₗ[M.F] Ω[M.K⁄M.F] := LinearEquiv.ofBijective φ hbij
  let E : Submodule M.F M.K := (w097822 M.F M.K).comap e.toLinearMap
  have w428092 : E.map e.toLinearMap = w097822 M.F M.K :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  let w038366 : E ≃ₗ[M.F] w097822 M.F M.K :=
    (e.submoduleMap E).trans (LinearEquiv.ofEq _ _ w428092)
  have w667136 : FiniteDimensional M.F E := LinearEquiv.finiteDimensional w038366.symm
  obtain ⟨E', w745764, hrk⟩ := w178182 M Γ E w667136
  let w155750 : E' →ₗ[M.v760515] Ω[Γ.L⁄M.v760515] :=
    { toFun := fun s => s.1 • KaehlerDifferential.D M.v760515 Γ.L (Γ.ρ z)
      map_add' := fun a b => by simp [add_smul]
      map_smul' := fun a s => by simp [smul_assoc] }
  have hψ : ∀ s, w155750 s ∈ w097822 M.v760515 Γ.L := by
    intro s
    have hs : s.1 ∈ (E' : Set Γ.L) := s.2
    rw [w745764] at hs
    obtain ⟨f, hf, w596599⟩ := hs
    have hfE : f.1 • KaehlerDifferential.D M.F M.K z.1 ∈ w097822 M.F M.K := by
      rw [hz]; exact hf
    have := w388331 M Γ f z hfE
    show s.1 • KaehlerDifferential.D M.v760515 Γ.L (Γ.ρ z) ∈ w097822 M.v760515 Γ.L
    rw [← w596599]; exact this
  let ψ : E' →ₗ[M.v760515] w097822 M.v760515 Γ.L := LinearMap.codRestrict _ w155750 hψ
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have h0 : s.1 • KaehlerDifferential.D M.v760515 Γ.L (Γ.ρ z) = 0 := congrArg Subtype.val hs
    rcases smul_eq_zero.mp h0 with h | h
    · exact Subtype.ext h
    · exact absurd h hD
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [← w333139, ← w977443, ← w038366.finrank_eq, ← hrk]
  exact hle

end w439130.w285463
