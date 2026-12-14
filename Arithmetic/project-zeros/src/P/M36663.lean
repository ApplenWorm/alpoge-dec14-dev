module

public import P.M31066

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w920300.w541013.w964170.w689258
open w357961 w357961.w080701 w883580.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem w577046 (b : Module.Basis D ℤ O) {n : ℕ} (x : w778835 D n) (j : D) :
    b.repr (w883580.Field.w136914 b x) j = ((x j).val : ℤ) := by
  unfold w883580.Field.w136914
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem w147857 (b : Module.Basis D ℤ O) {n : ℕ} (a : ℕ) (x : w778835 D n) :
    w909024 b a (w883580.Field.w136914 b x) = fun k => (((x k).val : ℕ) : ZMod a) := by
  funext k
  simp only [w909024, w577046]
  push_cast
  rfl

theorem w090722 (b : Module.Basis D ℤ O) {s : ℕ} [NeZero s] (x : w778835 D s) : w154501 b (w883580.Field.w136914 b x) ≤ s := by
  unfold w154501
  refine Finset.sup_le fun k _ => ?_
  rw [w577046, Int.natAbs_natCast]
  exact (ZMod.val_lt (x k)).le

end w920300.w541013.w964170.w689258

end
