import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w412223

theorem w209072 {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (P : ValuationSubring K) (hF : ∀ c : F, algebraMap F K c ∈ P) (hδ : ∀ f ∈ P, δ f ∈ P)
    {ω : Ω[K⁄F]} (hω : ω ∈ w334086 F (P : Set K)) : δ.liftKaehlerDifferential ω ∈ P := by
  unfold w334086 at hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact mul_mem hc (hδ u hu)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul K a x, LinearMap.map_smul, smul_eq_mul]
    exact mul_mem (hF a) hx

end w412223

theorem w412223 : w318900 := by
  intro w670215 w740175 M Γ s z hs
  simp only [w097822, Submodule.mem_iInf]
  intro Q hQ
  obtain ⟨A, hA⟩ := w670215 M Γ Q hQ
  obtain ⟨c, hc, w970366, -⟩ := hA.w667821
  have w093242 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hA.le (w970366 hx)
  obtain ⟨-, w552476, -⟩ := M.atlas.w667821 c hc
  obtain ⟨δ, -, -, w481518, -, w418967⟩ := w740175 M Γ ⟨c.2, w093242 w552476⟩ c hc w093242 rfl
  obtain ⟨f', hf', hDz⟩ := w418967 z
  have hsA : s.1 * f'.1 ∈ A := by
    obtain ⟨a, ha, w772803⟩ := hA.normal (s.1 * f'.1) (fun P hP w261986 => by
      simp only [w097822, Submodule.mem_iInf] at hs
      have h1 := w412223.w209072 δ P hP (w481518 P hP (fun x hx => w261986 (w970366 hx)))
        (hs P hP)
      rwa [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, ← hf',
        smul_eq_mul] at h1)
    exact hA.w215269 _ (mul_mem s.2 f'.2) a ha w772803
  rw [hDz, smul_smul, ← map_mul]
  apply Submodule.subset_span
  refine ⟨Γ.ρ (s * f'), ?_, Γ.ρ ⟨c.2, w093242 w552476⟩, ?_, rfl⟩
  · rw [← hA.image]; exact ⟨s * f', hsA, rfl⟩
  · rw [← hA.image]; exact ⟨_, w970366 w552476, rfl⟩

end w439130.w285463
