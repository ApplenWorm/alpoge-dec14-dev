module
public import P.M27550
import P.M10891
import P.M18843
import P.M58991
import P.M64608
import P.M65838
import P.M95519
import P.M59505

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.w832911
open w357961 w903466 v767560 w080701

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w126040 (ν : h.v001272) (s : Finset (v921748 L)) (u : ∀ p : v921748 L, (h.A.res p.1.P).M.F)
    (w850081 : ∀ p, (u p).v463997 = 0) {y : h.W.M.F} (hy : h.w152852 y) :
    ∫ a, w344779 h ν s u (y.step a) = -h.w664959 ν y + ∑ p ∈ s, h.w866283 p * w530770 (h.w420401 p y) (u p) := by
  classical
  have hfin := hy.1
  have hb : ∀ p, Integrable fun a =>
      (h.v485645 p).T.w605439 ((h.v485645 p).w199037 (y.step a)) (ν.n p).pt.1 := fun p =>
    w560912.w517048 hfin (fun S => (h.v485645 p).T.w605439 ((h.v485645 p).w199037 S) (ν.n p).pt.1)
      (by rw [w877358.w422231]; exact v556251.w753899 (ν.n p).pt.2)
      (by rw [w877358.w557385, v556251.w286355.w389573 (ν.n p).pt.2]; exact ν.w907786 p)
  have w424931 : ∀ p a, (h.w420401 p y).step a = (h.res p).red (y.step a) := fun p a => by
    simp [v166225.w420401, w507421.w420401, w560912.w040377]
  have hip : ∀ p, Integrable fun a => w530770 (w560912.v777704 ((h.res p).red (y.step a))) (u p) := fun p => by
    simpa [w424931, w850081] using w560912.w527455 (h.w420401 p y) (u p)
  have w109736 : ∀ p, w530770 (h.w420401 p y) (u p) = ∫ a, w530770 (w560912.v777704 ((h.res p).red (y.step a))) (u p) :=
    fun p => by rw [w560912.w447700]; simp [w424931, w850081]
  have w155652 : ∀ p, (h.v485645 p).b y (ν.n p) =
      ∫ a, (h.v485645 p).T.w605439 ((h.v485645 p).w199037 (y.step a)) (ν.n p).pt.1 :=
    fun p => (h.v485645 p).w832949 y hfin _ (ν.w907786 p)
  have hd := Ext.w141334 h.toExt hy
  have hB := integrable_finset_sum ν.supp fun p _ => (hb p).const_mul (h.w866283 p)
  have hI := integrable_finset_sum s fun p _ => (hip p).const_mul (h.w866283 p)
  have w600512 : Integrable fun a => h.w445346 (y.step a) +
      ∑ p ∈ ν.supp, h.w866283 p * (h.v485645 p).T.w605439 ((h.v485645 p).w199037 (y.step a)) (ν.n p).pt.1 :=
    hd.add hB
  simp only [w344779]
  rw [integral_add w600512 hI, integral_add hd hB,
    integral_finset_sum _ fun p _ => (hb p).const_mul (h.w866283 p),
    integral_finset_sum _ fun p _ => (hip p).const_mul (h.w866283 p)]
  simp only [integral_const_mul, ← w155652, ← w109736, v166225.w664959, Ext.v319926]
  ring

end w883580.Field.w832911
