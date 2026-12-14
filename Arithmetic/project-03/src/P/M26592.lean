module
public import P.M46938
public import P.M16439

@[expose] public section

noncomputable section
namespace w387988.w898504.w985996
open Finset Real

variable {Ω α α' β γ : Type}

theorem w651252 (hL : w003576) {μ : w403676 Ω} (hμ : μ.w249543) (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (w079372 : μ.w321621 Y Z) (w655231 : μ.w321621 Z Y) : μ.w974530 X Y = μ.w974530 X Z :=
  le_antisymm ((hL μ X Z Y hμ).2.2.2.1 w079372) ((hL μ X Y Z hμ).2.2.2.1 w655231)

theorem w053731 (μ : w403676 Ω) (X : Ω → α) (X' : Ω → α') (Y : Ω → β) :
    μ.w974530 (fun ω => (X ω, X' ω)) Y = μ.w974530 (fun ω => (X' ω, X ω)) Y := by
  unfold w403676.w974530
  congr 1
  exact (w386341.w089765 μ (fun ω => ((X' ω, X ω), Y ω))
    (f := fun p : (α' × α) × β => ((p.1.2, p.1.1), p.2)) fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2)

theorem w451522 (hL : w003576) {μ : w403676 Ω} (hμ : μ.w249543) (X : Ω → α) (X' : Ω → α')
    (Y : Ω → β) (h₁ : μ.w321621 (fun ω => (Y ω, X ω)) X') (h₂ : μ.w321621 (fun ω => (Y ω, X' ω)) X) :
    μ.w974530 X Y = μ.w974530 X' Y := by
  have e₁ := (hL μ X Y X' hμ).2.2.2.2.2
  have e₂ := (hL μ X' Y X hμ).2.2.2.2.2
  have z₂ : μ.w974530 X (fun ω => (Y ω, X' ω)) = 0 := (hL μ X (fun ω => (Y ω, X' ω)) X hμ).2.2.2.2.1 h₂
  have z₁ : μ.w974530 X' (fun ω => (Y ω, X ω)) = 0 := (hL μ X' (fun ω => (Y ω, X ω)) X' hμ).2.2.2.2.1 h₁
  have hs := w053731 μ X X' Y
  linarith

end w387988.w898504.w985996
