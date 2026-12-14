module
public import P.M04735
import P.M75172

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701

variable {Γ Δ : Type}

theorem w681081 [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] [DecidableEq Γ] [DecidableEq Δ]
    {V : w131897 → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (w451795 : ∀ A : Finset (Γ × Δ), v780494 (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : w131897 → Γ} (w943045 : w369767 Ê) (h₀ : v780494 (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : w131897 → Δ, w369767 (v908891 Ê Z) ∧ v780494 (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ :=
  w482158.w671977 hV w451795 w943045 h₀

theorem w387578 {α : Type} [Fintype α] [Fintype Γ] [DecidableEq Γ] {T : w131897 → α} (hT : w369767 T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    v780494 (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + v780494 (fun o => T o ∉ G) :=
  w482158.w857835 hT φ hφ hc A

end w883580
