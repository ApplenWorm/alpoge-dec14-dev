module
public import P.M95510
public import P.M44968

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

variable {q : ℕ} (β : L ≃ₐ[ℚ] L)

theorem w432699 (x : w778835 w.D q) (j : w.D) : (w.v072991 β).repr (w136914 (w.v072991 β) x) j = ((x j).val : ℤ) := by
  rw [w136914, Module.Basis.repr_sum_self]

theorem w409168 {X : w131897 → w778835 w.D q} (hX : Loc X) : Loc (w.w623945 β X) :=
  hX.comp (w136914 (w.v072991 β))

theorem w024311 [NeZero q] : Fintype.card (w778835 w.D q) = q ^ Fintype.card w.D := by
  rw [Fintype.card_fun, ZMod.card]

theorem w289593 [NeZero q] : Function.Injective (fun x : w778835 w.D q => w136914 (w.v072991 β) x) := by
  intro x y hxy
  funext j
  have h := w.w432699 β x j
  rw [show w136914 (w.v072991 β) x = w136914 (w.v072991 β) y from hxy, w.w432699 β y j] at h
  exact ZMod.val_injective _ (by exact_mod_cast h.symm)

theorem w155936 [NeZero q] (x : w778835 w.D q) :
    NumberField.house ((w136914 (w.v072991 β) x : 𝓞 L) : L) ≤ w.w809109 * Fintype.card w.D * q := by
  have hc : 0 ≤ w.w809109 := by linarith [w.w949725.hundred]
  have hj : ∀ j, (|(w.v072991 β).repr (w136914 (w.v072991 β) x) j| : ℝ) ≤ q := by
    intro j
    rw [w.w432699 β x j, Int.cast_natCast, Nat.abs_cast]
    exact_mod_cast (ZMod.val_lt (x j)).le
  calc NumberField.house ((w136914 (w.v072991 β) x : 𝓞 L) : L)
      ≤ w.w809109 * ∑ j, (|(w.v072991 β).repr (w136914 (w.v072991 β) x) j| : ℝ) := (w.w949725.house β _).2
    _ ≤ w.w809109 * ∑ _j : w.D, (q : ℝ) := by gcongr with j _; exact hj j
    _ = w.w809109 * Fintype.card w.D * q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem w090722 [NeZero q] (x : w778835 w.D q) : w154501 (w.v072991 β) (w136914 (w.v072991 β) x) ≤ q := by
  refine Finset.sup_le fun j _ => ?_
  rw [w.w432699 β x j, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

end w178017

end w883580.Field.v690086
