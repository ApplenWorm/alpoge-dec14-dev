module

public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383.w051597

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]

theorem w070809 {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] {f : A → B}
    (hf : v527728 f) : v527728 (Prod.map f (id : Y → Y)) := by
  rintro ⟨s, y⟩
  let e : {p : A × Y // Prod.map f id p = (s, y)} ≃ {a // f a = s} :=
    { toFun := fun p => ⟨p.1.1, congrArg Prod.fst p.2⟩
      invFun := fun a => ⟨(a.1, y), by simp [a.2]⟩
      left_inv := fun p => by
        obtain ⟨⟨a, y'⟩, hp⟩ := p
        have hy : y' = y := congrArg Prod.snd hp
        subst hy
        rfl
      right_inv := fun a => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf s]

theorem w396166 {act : Γ → Δ → Γ} {act' : Γ' → Δ → Γ'} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) {f : Γ' → Γ} (hf : v527728 f) (hbij : ∀ d, Function.Bijective fun a => act' a d)
    (hcomm : ∀ a d, f (act' a d) = act (f a) d) : Le act' (v663963 f hf ξ) y δ := by
  refine ⟨hbij, fun A X w611673 => ?_⟩
  have hU : w369767 fun o => (f (A o), X o) := w369767.comp w611673 (w070809 (Y := Δ) hf)
  have h3 := h.2 (fun o => f (A o)) X hU
  show dist (ξ.Y (fun o => f (A o)) ⊞₂ y.Y X) (ξ.Y (fun o => f (act' (A o) (X o))) ⊞₂ y.Y X) ≤ δ
  simp only [hcomm]
  exact h3

theorem w076592 {Θ : Type} [Fintype Θ] {act : Γ → Δ → Γ}
    (hbij : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (hφ : ∀ a d, φ (act a d) = φ a) :
    Le act (w062687 ρ φ (v665726 : w889322 w Γ)) (v665726 : w889322 w Δ) 0 := by
  refine ⟨hbij, fun A X _ => ?_⟩
  have hY : (w062687 ρ φ (v665726 : w889322 w Γ)).Y (fun o => act (A o) (X o)) = (w062687 ρ φ (v665726 : w889322 w Γ)).Y A := by
    show (v665726 : w889322 w Γ).Y (fun o => act (A o) (X o)) ⊞₂ ρ • w851296 w.A.tow058570 (fun o => φ (act (A o) (X o))) =
      (v665726 : w889322 w Γ).Y A ⊞₂ ρ • w851296 w.A.tow058570 (fun o => φ (A o))
    simp only [hφ]
    rfl
  rw [hY, dist_self]

end w920300.v477383.w051597
