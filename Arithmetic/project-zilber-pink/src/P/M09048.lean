module
public import P.M97227

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w617210 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    {Λ : w.w889322 sc ν w340002 a w257478} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → w131897 → w778835 w.D ω} (hG : w896872 K w340002 a Λ X pos ω W) :
    ∃ (k : w328301) (w554734 w628812 : w036615), (∀ γ, w205776 k (X γ) = w367733 w X pos W γ) ∧ (∀ α, w205776 k (W α) = W α) ∧
      w554734.Is (fun o α => X (pos α) o) ∧ w628812.Is (fun o α => W α o) ∧ w628812.w490609 (fun o γ => X γ o) ∧
      w554734.w490609 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) := by
  classical
  obtain ⟨w275999, w406260, w300802⟩ := w250976.mp hG.w650407
  let e : (κ → w778835 w.D ω) → (∀ γ, w778835 w.D (w340002 γ)) ≃ (∀ γ, w778835 w.D (w340002 γ)) := fun z =>
    Equiv.piCongrRight fun γ =>
      if h : ∃ α, pos α = γ then Equiv.addRight (w909024 (w.v072991 1) (w340002 γ) (w136914 (w.v072991 1) (z h.choose)))
      else Equiv.refl _
  obtain ⟨k, w578897, w053627⟩ := w707265 hG.w297900 w300802 e
  have w012985 : ∀ γ, w205776 k (X γ) = w367733 w X pos W γ := by
    intro γ
    funext o
    have h1 : w205776 k (X γ) o = e (fun α => W α o) (fun γ => X γ o) γ := congrFun (congrFun w578897 o) γ
    rw [h1]
    by_cases h : ∃ α, pos α = γ
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_pos h]
      unfold w367733
      rw [dif_pos h]
      rfl
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_neg h]
      unfold w367733
      rw [dif_neg h]
      rfl
  have w074345 : ∀ α, w205776 k (W α) = W α := fun α => funext fun o => congrFun (congrFun w053627 o) α
  let sp : ((∀ γ, w778835 w.D (w340002 γ)) × (κ → w778835 w.D ω)) ≃
      ((∀ α, w778835 w.D (w340002 (pos α))) × ((∀ γ : {γ // γ ∉ Set.range pos}, w778835 w.D (w340002 γ.1)) ×
        (κ → w778835 w.D ω))) :=
    ((Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range pos) (fun γ => w778835 w.D (w340002 γ))).prodCongr
      (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.piCongrLeft' (fun γ : Set.range pos => w778835 w.D (w340002 γ.1))
          (Equiv.ofInjective pos hG.inj).symm).prodCongr (Equiv.refl _)))
  have hu : w369767 (v908891 (fun o α => X (pos α) o)
      (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) :=
    w063112.w523873 hG.w650407 sp
  obtain ⟨w648140, -, w903072⟩ := w250976.mp hu
  obtain ⟨w554734, hBX, w617189⟩ := w369767.w503276 w648140 w903072
  obtain ⟨w628812, w739831, w072160⟩ := w369767.w503276 w406260 w300802.symm
  exact ⟨k, w554734, w628812, w012985, w074345, hBX, w739831, w072160, w617189⟩

end w883580.Field.v690086.w993584.w198344
