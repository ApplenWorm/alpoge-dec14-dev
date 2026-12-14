module
public import P.M08298
public import P.M21759

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383.w906757

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem w143741 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d)
    {A : w131897 → Γ} {X : w131897 → Δ} (h : w369767 fun o => (A o, X o)) :
    w369767 fun o => (act (A o) (X o), X o) := by
  have hf : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩
  exact w063112.w523873 h (Equiv.ofBijective _ hf)

theorem w920738 {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (w145985 θ ξ) (w145985 θ y) δ := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  have w671918 := w143741 h.1 w611673
  have e1 := v477383.w981258 θ ξ y A X w611673
  have e2 := v477383.w981258 θ ξ y (fun o => act (A o) (X o)) X w671918
  have w674330 := (w889322.w507280 ξ y _ w611673).w982659 w611673.1
  have w399631 := (w889322.w507280 ξ y _ w671918).w982659 w671918.1
  show dist (v036057 w.A.tow058570 θ (ξ.Y A) ⊞₂ v036057 w.A.tow058570 θ (y.Y X))
      (v036057 w.A.tow058570 θ (ξ.Y fun o => act (A o) (X o)) ⊞₂ v036057 w.A.tow058570 θ (y.Y X)) ≤ δ
  rw [← e1, ← e2]
  exact (w538842 w674330 w399631 θ).trans (h.2 A X w611673)

end w920300.v477383.w906757
