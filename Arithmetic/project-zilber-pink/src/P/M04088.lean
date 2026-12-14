module
public import P.M21008

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open scoped NNReal

namespace w883580.Field.v690086.w993584.w022412.w348559

open w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open scoped Classical in
theorem w694687 {κ ν : Type} (pos : κ → ν) (hpos : Function.Injective pos) (α₀ : κ) (x y : ν)
    (hx : pos α₀ = x) (hy : y ∉ Set.range pos) (σ : L ≃ₐ[ℚ] L) (w032288 : κ → ℕ → ℝ → ℝ≥0) :
    w178017.w140335 (Function.update pos α₀ y) σ w032288 = w178017.w140335 pos σ w032288 ∘ Equiv.swap (x, σ) (y, σ) := by
  classical
  have hyx : y ≠ x := fun h => hy ⟨α₀, hx.trans h.symm⟩
  have w500772 : ∀ β, Function.update pos α₀ y β = if β = α₀ then y else pos β := fun β => by
    rw [Function.update_apply]
  have hinj : Function.Injective (Function.update pos α₀ y) := by
    intro a b hab
    rw [w500772, w500772] at hab
    by_cases ha : a = α₀ <;> by_cases hb : b = α₀
    · rw [ha, hb]
    · rw [if_pos ha, if_neg hb] at hab
      exact absurd ⟨b, hab.symm⟩ hy
    · rw [if_neg ha, if_pos hb] at hab
      exact absurd ⟨a, hab⟩ hy
    · rw [if_neg ha, if_neg hb] at hab
      exact hpos hab
  funext ⟨γ, τ'⟩
  rw [Function.comp_apply]
  by_cases hτ : τ' = σ
  · rw [hτ]
    by_cases hγx : γ = x
    · rw [hγx, Equiv.swap_apply_left]
      simp only [w178017.w140335, if_true]
      rw [Function.extend_apply' _ _ _ ?_, Function.extend_apply' _ _ _ ?_]
      · rfl
      · rintro ⟨a, ha⟩
        exact hy ⟨a, ha⟩
      · rintro ⟨a, ha⟩
        rw [w500772] at ha
        by_cases h : a = α₀
        · rw [if_pos h] at ha
          exact hyx ha
        · rw [if_neg h] at ha
          exact h (hpos (ha.trans hx.symm))
    by_cases w584796 : γ = y
    · rw [w584796, Equiv.swap_apply_right]
      simp only [w178017.w140335, if_true]
      have h1 : Function.update pos α₀ y α₀ = y := by rw [w500772, if_pos rfl]
      rw [← hx, hpos.extend_apply]
      have h2 := hinj.extend_apply w032288 0 α₀
      rwa [h1] at h2
    have w713276 : (γ, σ) ≠ (x, σ) := fun h => hγx (congrArg Prod.fst h)
    have hne' : (γ, σ) ≠ (y, σ) := fun h => w584796 (congrArg Prod.fst h)
    rw [Equiv.swap_apply_of_ne_of_ne w713276 hne']
    simp only [w178017.w140335, if_true]
    by_cases hr : ∃ β, pos β = γ
    · obtain ⟨β, rfl⟩ := hr
      have hβ : β ≠ α₀ := fun h => hγx (by rw [h, hx])
      have hβ' : Function.update pos α₀ y β = pos β := by rw [w500772, if_neg hβ]
      rw [hpos.extend_apply]
      have h2 := hinj.extend_apply w032288 0 β
      rwa [hβ'] at h2
    · rw [Function.extend_apply' _ _ _ hr, Function.extend_apply' _ _ _ ?_]
      rintro ⟨a, ha⟩
      rw [w500772] at ha
      by_cases h : a = α₀
      · rw [if_pos h] at ha
        exact w584796 ha.symm
      · rw [if_neg h] at ha
        exact hr ⟨a, ha⟩
  · have w713276 : (γ, τ') ≠ (x, σ) := fun h => hτ (congrArg Prod.snd h)
    have hne' : (γ, τ') ≠ (y, σ) := fun h => hτ (congrArg Prod.snd h)
    rw [Equiv.swap_apply_of_ne_of_ne w713276 hne']
    simp only [w178017.w140335, if_neg hτ]

end w883580.Field.v690086.w993584.w022412.w348559
