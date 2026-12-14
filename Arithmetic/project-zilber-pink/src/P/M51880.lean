module
public import P.M73159
public import P.M91655
public import Mathlib.NumberTheory.NumberField.House

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w175832 : h.W.IsDense :=
  ⟨fun κ _ => Set.eq_univ_of_forall fun S ε hε => h.dense κ S ε hε, ⟨2, two_ne_zero, by norm_num⟩⟩

def v319926 (y : h.W.M.F) : ℝ := -∫ a, h.w445346 (y.step a)

structure IsRat (y : h.W.M.F) (R B : ℝ) : Prop where
  fin : h.w152852 y
  mean : y.v463997 = 0
  range : w080701.w032032 y R
  ht : h.v319926 y ≤ B

def v090508 (x : h.W.M.F) (R B e : ℝ) : Prop := ∃ y, h.IsRat y R B ∧ dist y x ≤ e

end Ext

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

structure v001272 where
  supp : Finset (v921748 L)
  n : ∀ p : v921748 L, (h.v485645 p).T.tow738040.X
  w907786 : ∀ p, (h.v485645 p).w907786 (n p) = 0

def w664959 (ν : h.v001272) (y : h.W.M.F) : ℝ :=
  h.v319926 y - ∑ p ∈ ν.supp, h.w866283 p * (h.v485645 p).b y (ν.n p)

structure w555175 (k : ℕ) extends w904492.v999155 h.W.M k where
  w858857 : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)
  cast : ∀ v, g v = toF (w858857 v)
  one : ∀ v, (w858857 v).det = 1
  fin : ∀ v, h.w152852 (z v)
  H : ℕ
  one_le : 1 ≤ H
  bound : ∀ v i j, NumberField.house ((w858857 v i j : 𝓞 L) : L) ≤ H

def w555175.w540751 {h : v166225 L} {k : ℕ} (E : h.w555175 k) (p : v921748 L) (E' : w904492.v999155 (h.A.res p.1.P).M k) : Prop :=
  (∀ v, E'.g v = (E.w858857 v).map p.1.ι) ∧ (∀ v, E'.z v = h.w420401 p (E.z v)) ∧ E'.R = E.R

end v166225

end w883580.Field
