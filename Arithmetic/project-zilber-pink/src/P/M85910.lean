module
public import P.M39298

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w904795 (σ : L ≃ₐ[ℚ] L) : h.w670872 σ Unit ⊤ = ⊤ := by
  refine le_antisymm le_top ?_
  calc (⊤ : h.W.M.Sub Unit) = h.w670872 (σ * σ⁻¹) Unit ⊤ := by rw [mul_inv_cancel, h.w024059]
    _ = h.w670872 σ Unit (h.w670872 σ⁻¹ Unit ⊤) := h.w394082 _ _ _
    _ ≤ h.w670872 σ Unit ⊤ := h.w497593 σ le_top

def w708684 (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : h.W.M.F :=
  w560912.v470658 ⟨h.w670872 σ Unit, fun _ _ hS => h.w497593 σ hS⟩ (fun S => h.w816947 σ S) (h.w904795 σ) y

theorem w967070 (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) (a : ℝ) : (h.w708684 σ y).step a = h.w670872 σ Unit (y.step a) :=
  w560912.w040377 _ _ _ y a

theorem w482967 (σ : L ≃ₐ[ℚ] L) (y z : h.W.M.F) : dist (h.w708684 σ y) (h.w708684 σ z) = dist y z :=
  (w560912.w371787 (L := h.W.M.Sub Unit) ⟨h.w670872 σ Unit, fun _ _ hS => h.w497593 σ hS⟩
    (fun S => h.w816947 σ S) (h.w904795 σ) (fun a b => h.w233497 σ a b)).dist_eq y z

theorem w483994 (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : (h.w708684 σ y).v463997 = y.v463997 ∧ h.w708684 σ 0 = 0 := by
  refine ⟨?_, w560912.w200962 _ _ _⟩
  have hip := w560912.w008466 (L := h.W.M.Sub Unit) ⟨h.w670872 σ Unit, fun _ _ hS => h.w497593 σ hS⟩
    (fun S => h.w816947 σ S) (h.w904795 σ) (fun a b => h.w233497 σ a b) (w560912.v777704 ⊤) y
  rw [w560912.w051598] at hip
  have ht : ((⟨h.w670872 σ Unit, fun _ _ hS => h.w497593 σ hS⟩ : h.W.M.Sub Unit →o h.W.M.Sub Unit) ⊤) = ⊤ :=
    h.w904795 σ
  rw [ht] at hip
  rw [← w560912.w259590, ← w560912.w259590]
  exact hip

theorem w796744 (σ τ : L ≃ₐ[ℚ] L) (y : h.W.M.F) :
    h.w708684 (σ * τ) y = h.w708684 σ (h.w708684 τ y) ∧ h.w708684 1 y = y := by
  refine ⟨w560912.ext ?_, w560912.ext ?_⟩ <;> funext a
  · rw [h.w967070, h.w967070, h.w967070, h.w394082]
  · rw [h.w967070, h.w024059]

theorem w909820 (σ : L ≃ₐ[ℚ] L) (g : w354531 v642603) (y : h.W.M.F) : h.w708684 σ (g • y) = g • h.w708684 σ y := by
  refine w560912.ext ?_
  funext a
  rw [w058570.v050755, w058570.v050755, h.w967070, w058570.w372066, w058570.w372066,
    h.w967070, h.w254897]

end Ext

end w883580.Field
