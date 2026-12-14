module

public import P.M00513
public import P.M48366
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046.w867670

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383

variable {w : w883580.w178017}

theorem w795291 {Γ₀ w965044 : Type} [Fintype Γ₀] [Fintype w965044] {f : Γ₀ → w965044 → Γ₀}
    (hf : ∀ d, Function.Bijective fun a => f a d) : v527728 (fun p : Γ₀ × w965044 => f p.1 p.2) := by
  intro c
  have e : {p : Γ₀ × w965044 // f p.1 p.2 = c} ≃ w965044 :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hf d).2 c).choose, d), ((hf d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        apply Subtype.ext
        exact Prod.ext ((hf d).1 (((hf d).2 c).choose_spec.trans hp.symm)) rfl
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem w030432 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ S Λ e τ : ℝ}
    (h : Le act ξ y δ) (hξ : v974137 ξ S Λ e) (w551961 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (g₁ : Γ' → Γ) (hg₁ : v527728 g₁) (g₂ : Δ' → Δ) (hg₂ : v527728 g₂)
    (w640850 : ∀ d, Function.Bijective fun a => act' a d)
    (hU : ∀ (P : w131897 → Γ') (R : w131897 → Δ'), w369767 (fun o => (P o, R o)) →
      w369767 (fun o => (g₁ (P o), g₂ (R o))))
    (hw : ∀ (P : w131897 → Γ') (R : w131897 → Δ'), w369767 (fun o => (P o, R o)) →
      v780494 (fun o => g₁ (act' (P o) (R o)) ≠ act (g₁ (P o)) (g₂ (R o))) ≤ τ) :
    Le act' (v663963 g₁ hg₁ ξ) (v663963 g₂ hg₂ y) (δ + e + Λ * w001460 τ S) := by
  refine ⟨w640850, fun P R hPR => ?_⟩
  have w611673 := hU P R hPR
  have h1 := h.2 (fun o => g₁ (P o)) (fun o => g₂ (R o)) w611673
  have hX1 : w369767 fun o => act (g₁ (P o)) (g₂ (R o)) :=
    w723595 (w795291 h.1) (fun o => (g₁ (P o), g₂ (R o))) w611673
  have hX2 : w369767 fun o => g₁ (act' (P o) (R o)) :=
    w723595 hg₁ _ (w723595 (w795291 w640850) (fun o => (P o, R o)) hPR)
  have hm := hξ _ _ hX2 hX1 τ w551961 hτ1 (hw P R hPR)
  show dist (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))) ≤ δ + e + Λ * w001460 τ S
  have h3 := w903466.w933315 (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o)))) (y.Y (fun o => g₂ (R o)))
  rw [dist_self, add_zero] at h3
  linarith [dist_triangle (ξ.Y (fun o => g₁ (P o)) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o))) ⊞₂ y.Y (fun o => g₂ (R o)))
      (ξ.Y (fun o => g₁ (act' (P o) (R o))) ⊞₂ y.Y (fun o => g₂ (R o))),
    dist_comm (ξ.Y (fun o => act (g₁ (P o)) (g₂ (R o)))) (ξ.Y (fun o => g₁ (act' (P o) (R o))))]

end w920300.v173046.w867670
