module
public import P.M95573
import P.M11882
import P.M11041
import P.M07773

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466 w829237
namespace v232698
variable {R : w913560} (S : v232698 R)

theorem w579976 {x : S.X} {y} (h : S.v208099 y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, fun _ ⟨_, h', hr⟩ => hr ▸ (w668408.w809363 h'.1).2⟩ ⟨y, h, rfl⟩
theorem w279149 (x : S.X) : ∃ y, S.v208099 y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, hy, le⟩ := w650739 (S.w851747 x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y', hy', rfl⟩, lt⟩ :=
      exists_lt_of_csInf_lt (s := {r | ∃ y, S.v208099 y x.1 ∧ r = S.ht y})
        ⟨_, S.rep x, S.w851747 x, rfl⟩ (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y', hy', by rwa [dist_self], lt⟩
  exact ⟨y, hy, le_antisymm le (S.w579976 hy)⟩
theorem w761981 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.v832321 a) :
    ∃ y, S.v208099 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, w904492.w327685 (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, hy, hD⟩ := S.w279149 x
  have range := w352097.w235287 (fun i => by positivity)
    ((w352097.w503979 S).const_mul_left (a : ℝ)) 0
  simp only [add_zero] at range
  obtain ⟨y', hy', le, w501155⟩ := w154547 hy range fun ε hε =>
    ⟨a, x.1, hx, by rwa [dist_self], .of_forall fun _ => le_rfl⟩
  exact ⟨y', hy', le_antisymm (le.trans hD.le) (S.w579976 hy'), w501155⟩
theorem w285291 (x : S.X) : 0 ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.w279149 x
  exact hD ▸ (w668408.w809363 hy.1).2
private theorem w468878 (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, hy, hD⟩ := S.w279149 x
  obtain ⟨y', hy', le, -⟩ := v208099.smul hy t
  exact (S.w579976 (x := t • x) hy').trans (le.trans_eq (by rw [hD]))
theorem w179796 (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine le_antisymm (S.w468878 t x) ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using S.w285291 (0 • x)
  · have back := S.w468878 t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    have tpos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    calc (t : ℝ) * S.D x ≤ t * ((t : ℝ)⁻¹ * S.D (t • x)) := by gcongr
      _ = S.D (t • x) := by rw [← mul_assoc, mul_inv_cancel₀ tpos.ne', one_mul]
private theorem w766315 (g : w675311) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.w279149 x
  obtain ⟨hy', e⟩ := v208099.v481252 hy g
  exact (S.w579976 (x := g • x) hy').trans (e.trans hD).le
theorem w071747 (g : w675311) (x : S.X) : S.D (g • x) = S.D x :=
  le_antisymm (S.w766315 g x) (by simpa using S.w766315 g⁻¹ (g • x))
theorem w417725 (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, hy, hD⟩ := S.w279149 x
  obtain ⟨y', hy', hD'⟩ := S.w279149 z
  obtain ⟨h, le⟩ := v208099.box hy hy'
  exact (S.w579976 (x := x ⊞ z) h).trans (le.trans_eq (by rw [hD, hD']))
theorem w518340 : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c =>
    isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, hy, le⟩ := w650739 (S.w851747 x) (c := c) fun ε hε => by
    obtain ⟨x', hx', w305471⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y', hy', hD⟩ := S.w279149 x'
    exact ⟨x'.1, x'.2, y', hy', w305471, hD.trans_lt (lt_add_of_le_of_pos hx' hε)⟩
  exact (S.w579976 hy).trans le
theorem w092833 (a : ℝ≥0) (x : S.X) : S.D (S.v311397 a x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.w279149 x
  obtain ⟨y', hy', le, -⟩ := v208099.v311397 hy a
  exact (S.w579976 (x := S.v311397 a x) hy').trans (le.trans hD.le)
theorem w445673 (a : ℝ≥0) (x : S.X) : w225675 (S.v311397 a x) ≤ w225675 x := by
  have fix : S.w179099 a 0 = 0 :=
    w346638 (w647756 (S := S)) (.of_forall fun _ => w352097.w291664 _)
  have short := (w216309 S a).dist_le_mul x.1 0
  rw [fix, NNReal.coe_one, one_mul] at short
  exact short
theorem w477780 (x : S.X) : Tendsto (fun a => S.v311397 a x) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨x', hx', w305471⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a + 1, fun a' ha' => ?_⟩
  have short := (w216309 S a').dist_le_mul x.1 x'
  rw [w875469 ha ha', NNReal.coe_one, one_mul] at short
  exact (dist_triangle _ x' _).trans_lt
    ((add_lt_add (short.trans_lt w305471) (dist_comm x.1 x' ▸ w305471)).trans_eq (add_halves ε))
theorem w601312 : Dense (⋃ a, S.v832321 a) := fun x =>
  mem_closure_of_tendsto (S.w477780 x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.w396231 a x.1 x.2⟩)
end v232698

end w357961.w075803
