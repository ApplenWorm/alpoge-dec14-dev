module

public import P.M66584
public import P.M20991

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w047084
open w903466
variable {L : Type*} [w694147 L]

section Icc
variable {b a : L} [hba : Fact (b ≤ a)]

theorem w406785 (T : Icc b a) (U : L) :
    val (T ⊓ w255355 b a U) = val (T.1 ⊓ U) - val (b ⊓ U) := by
  have hb : b ≤ T.1 := T.2.1
  have hT : (T ⊓ w255355 b a U).1 = T.1 ⊓ U ⊔ b := by
    change T.1 ⊓ (U ⊓ a ⊔ b) = T.1 ⊓ U ⊔ b
    rw [← inf_sup_assoc_of_le _ hb, ← inf_assoc, inf_eq_left.2 (inf_le_left.trans T.2.2)]
  have hm := w919496.w391512 (T.1 ⊓ U) b
  rw [inf_right_comm, inf_eq_right.2 hb] at hm
  rw [w694147.w044361, hT]
  linarith

theorem w519634 (T : Icc b a) (x : w560912 L) :
    w530770 (v777704 T) (v163401 b a x) = w530770 (v777704 T.1) x - w530770 (v777704 b) x := by
  rw [w881173, w881173, w881173,
    ← integral_sub (w164374 _ _) (w164374 _ _)]
  congr 1
  ext c
  have hs : (v163401 b a x).step c = w255355 b a (x.step c) := by
    unfold w560912.v163401
    exact w560912.w375665 _ _ _ _ _ _ _
  rw [hs, w406785, w694147.w044361]
  split_ifs <;> ring

theorem w382896 (x : w560912 L) : (v163401 b a x).v463997 = w530770 (v777704 a) x - w530770 (v777704 b) x := by
  rw [← w259590, w519634]
  rfl

variable {x x' : w560912 L}

end Icc

end w357961.w560912.w047084
