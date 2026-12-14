module

public import P.M66740
public import P.M53651
public import P.M20033
public import P.M59052
public import P.M00764
public import P.M71743
public import P.M09766
public import P.M61199
public import P.M47490

@[expose] public section

namespace w920300.w842245

noncomputable section

open NumberField IsDedekindDomain

theorem w425514 (h : w165825) : w507275 := by
  intro K L _ _ _ _ _ _ s₀ _
  classical
  let N : w432428 (L ≃ₐ[K] L) := fun V _ _ _ ρ =>
    (analyticOrderAt (Classical.choose (w512227 h ρ)) s₀).toNat
  have hN : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[K] L) V) (f : ℂ → ℂ),
      w064071 (w682963 ρ) (Module.finrank ℂ ρ.invariants) f →
        analyticOrderAt f s₀ = (N V ρ : ℕ∞) := by
    intro V _ _ _ ρ f hf
    have h1 := Classical.choose_spec (w512227 h ρ)
    rw [w685783 hf h1]
    exact (ENat.coe_toNat (v796581 h1 s₀)).symm
  have w081924 : w588024 N := by
    refine ⟨?_, ?_⟩
    · intro V V' _ _ _ _ _ _ ρ ρ' ⟨e⟩
      obtain ⟨hc, hm⟩ := w020089 ρ ρ' e
      have key : ∀ f, w064071 (w682963 ρ) (Module.finrank ℂ ρ.invariants) f →
          w064071 (w682963 ρ') (Module.finrank ℂ ρ'.invariants) f := fun f hf => by
        rw [hc, hm] at hf
        exact hf
      have h2 := hN V' ρ' _ (key _ (Classical.choose_spec (w512227 h ρ)))
      change (analyticOrderAt (Classical.choose (w512227 h ρ)) s₀).toNat = N V' ρ'
      rw [h2, ENat.toNat_coe]
    · intro V W _ _ _ _ _ _ ρ σ
      have h1 := Classical.choose_spec (w512227 h ρ)
      have h2 := Classical.choose_spec (w512227 h σ)
      obtain ⟨hc, hm⟩ := w739834 ρ σ
      have h3 : w064071 (w682963 (ρ.prod σ)) (Module.finrank ℂ (ρ.prod σ).invariants)
          (Classical.choose (w512227 h ρ) * Classical.choose (w512227 h σ)) := by
        rw [hc, hm]
        exact w268272 h1 h2
      have h4 := hN (V × W) (ρ.prod σ) _ h3
      rw [analyticOrderAt_mul (h1.1.analyticAt s₀) (h2.1.analyticAt s₀), hN V ρ _ h1,
        hN W σ _ h2] at h4
      exact_mod_cast h4.symm
  obtain ⟨W, _, _, _, τ, hτ⟩ := w159497 w081924
  refine ⟨W, inferInstance, inferInstance, inferInstance, τ, ?_, ?_⟩
  · intro V _ _ _ ρ P hP f hf w728137
    rw [hN V ρ f (w998290 ρ P hP f hf w728137), hτ]
  · intro M Z w512847 w146146
    rw [hN _ _ Z (w262361 M Z w512847 w146146), hτ, w460524]

end

end w920300.w842245
