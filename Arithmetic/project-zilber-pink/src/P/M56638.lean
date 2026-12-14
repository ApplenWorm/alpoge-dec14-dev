module
public import P.M85910
public import P.M45170
public import P.M49347
public import P.M35144
public import P.M12969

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

theorem star (I J : Finset v642603) (hIJ : Disjoint I J) (S T : h.W.M.Sub Unit)
    (hS : v747052.v968609 (w127576 w142571.v818032 h.W.F I) Unit S) (hT : v747052.v968609 (w127576 w142571.v818032 h.W.F J) Unit T) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, w322504.w553964 (S ⊓ h.w670872 σ Unit T) = Fintype.card h.D * w322504.w553964 S * w322504.w553964 T := by
  have hd : (0 : ℝ) < Fintype.card h.D := by
    haveI : Nonempty h.D := h.b.index_nonempty
    exact_mod_cast Fintype.card_pos
  have h1 := w234940.w780221 h S T
  have h2 := w313321.v255836 h.A.prod hIJ (h.e Unit S) (w234940.w523306 h I S hS) (h.e Unit T)
    (w234940.w523306 h J T hT)
  rw [h2, h.w878645, h.w878645] at h1
  have h3 : (Fintype.card h.D : ℝ) * ∑ᶠ σ : L ≃ₐ[ℚ] L, w322504.w553964 (S ⊓ h.w670872 σ Unit T) =
      Fintype.card h.D * (Fintype.card h.D * w322504.w553964 S * w322504.w553964 T) := by
    rw [← h1]; ring
  exact mul_left_cancel₀ hd.ne' h3

theorem w027116 (I J : Finset v642603) (hIJ : Disjoint I J) (y u : h.W.M.F) (hy : h.w152852 y) (hu : h.w152852 u)
    (hyI : ∀ a, v747052.v968609 (w127576 w142571.v818032 h.W.F I) Unit (y.step a))
    (w556180 : ∀ a, v747052.v968609 (w127576 w142571.v818032 h.W.F J) Unit (u.step a)) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, w530770 y (h.w708684 σ u) = Fintype.card h.D * y.v463997 * u.v463997 := by
  exact w234940.w230471 h (fun I J hIJ S T hS hT => h.star I J hIJ S T hS hT) I J hIJ y u hy hu hyI w556180

theorem w390782 (p : h.W.M.F) (hp : w610132 p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, w530770 y (h.w708684 σ p) = Fintype.card h.D * y.v463997 * p.v463997 := by
  exact w234940.w492426 h (fun I J hIJ y u hy hu hyI w556180 => h.w027116 I J hIJ y u hy hu hyI w556180) p hp y

end Ext

end w883580.Field
