module

public import P.M93831
public import P.M92413
public import P.M37323

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w493791

open w883580 w357961 w357961.w080701 w903466 w920300

variable {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' w856897 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (w856897 α)]

theorem w403833 (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1))
    (X' : ∀ k : σ × Fin N, w131897 → ZMod (q' k.1)) (hU : w369767 (fun ω k => (X₁ k ω, E k ω, X' k ω))) :
    w369767 (fun ω k => w606825 ch X₁ E X' k ω) := by
  let h : ∀ k : σ × Fin N, ZMod (w856897 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun k b =>
    if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((w856897 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
  let sh : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) ≃
      ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) := fun k =>
    { toFun := fun p => (p.1 + h k p.2, p.2)
      invFun := fun p => (p.1 - h k p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 := w357961.w075803.w110713.w523873 hU (Equiv.piCongrRight sh)
  have h2 : (fun ω => (Equiv.piCongrRight sh) (fun k => (X₁ k ω, E k ω, X' k ω))) =
      fun ω k => (w606825 ch X₁ E X' k ω, (E k ω, X' k ω)) := by
    funext ω k
    simp only [Equiv.piCongrRight_apply, sh, h, Equiv.coe_fn_mk, w606825]
    by_cases hk : k.1 ∈ ch <;> simp [hk, add_assoc]
  rw [h2] at h1
  exact w572606 h1

end w920300.w493791
