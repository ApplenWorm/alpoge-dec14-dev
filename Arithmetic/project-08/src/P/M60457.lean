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
private theorem w469327 (x : S.X) : {r | ∃ y, S.v208099 y x.1 ∧ r = S.ht y}.Nonempty :=
  ⟨_, _, S.w851747 x, rfl⟩
private theorem w845569 (x : S.X) : ∀ r ∈ {r | ∃ y, S.v208099 y x.1 ∧ r = S.ht y}, 0 ≤ r := by
  rintro _ ⟨y, h, rfl⟩
  exact (w668408.w809363 h.1).2

theorem w579976 {x : S.X} {y} (h : S.v208099 y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, S.w845569 x⟩ ⟨y, h, rfl⟩
theorem w279149 (x : S.X) : ∃ y, S.v208099 y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, rep, le⟩ := w650739 (S.w851747 x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y, rep, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.w469327 x) (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y, rep, (dist_self _).trans_lt hε, lt⟩
  exact ⟨y, rep, le.antisymm (S.w579976 rep)⟩
theorem w761981 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.v832321 a) :
    ∃ y, S.v208099 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, w904492.w327685 (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, rep, least⟩ := S.w279149 x
  obtain ⟨y', w177215, le, w501155⟩ := w154547 rep (n := fun i => ⌈(a : ℝ) * S.lam i⌉₊)
    (w352097.w235287 (fun i => by positivity) ((w352097.w503979 S).const_mul_left a) 0)
    fun ε hε => ⟨a, x.1, hx, (dist_self _).trans_lt hε, .of_forall fun _ => le_rfl⟩
  exact ⟨y', w177215, (le.trans_eq least).antisymm (S.w579976 w177215), w501155⟩
theorem w285291 (x : S.X) : 0 ≤ S.D x := le_csInf (S.w469327 x) (S.w845569 x)
private theorem w468878 (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, rep, least⟩ := S.w279149 x
  obtain ⟨y', w177215, le, -⟩ := rep.smul t
  exact (S.w579976 (x := t • x) w177215).trans (least ▸ le)
theorem w179796 (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine (S.w468878 t x).antisymm ?_
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [NNReal.coe_zero, zero_mul] using S.w285291 _
  · have back := S.w468878 t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    exact (le_inv_mul_iff₀ (NNReal.coe_pos.2 ht.bot_lt)).1 back
private theorem w766315 (g : w675311) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.w279149 x
  exact (S.w579976 (x := g • x) (rep.v481252 g).1).trans_eq ((rep.v481252 g).2.trans least)
theorem w071747 (g : w675311) (x : S.X) : S.D (g • x) = S.D x :=
  (S.w766315 g x).antisymm (by simpa only [inv_smul_smul] using S.w766315 g⁻¹ (g • x))
theorem w417725 (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, rep, least⟩ := S.w279149 x
  obtain ⟨y', w177215, w749715⟩ := S.w279149 z
  exact (S.w579976 (x := x ⊞ z) (rep.box w177215).1).trans (least ▸ w749715 ▸ (rep.box w177215).2)
theorem w518340 : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, rep, le⟩ := w650739 (S.w851747 x) (c := c) fun ε hε => by
    obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y, rep, least⟩ := S.w279149 z
    exact ⟨z.1, z.2, y, rep, close, (least.trans_le hz).trans_lt (lt_add_of_pos_right c hε)⟩
  exact (S.w579976 rep).trans le
theorem w092833 (a : ℝ≥0) (x : S.X) : S.D (S.v311397 a x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.w279149 x
  obtain ⟨y', w177215, le, -⟩ := rep.v311397 a
  exact (S.w579976 (x := S.v311397 a x) w177215).trans (le.trans_eq least)
theorem w445673 (a : ℝ≥0) (x : S.X) : w225675 (S.v311397 a x) ≤ w225675 x := by
  have short := (w216309 S a).dist_le_mul x.1 0
  rwa [w346638 w647756 (.of_forall fun _ => w352097.w291664 _), NNReal.coe_one, one_mul] at short
theorem w477780 (x : S.X) : Tendsto (fun a => S.v311397 a x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop (a + 1)] with a' ha'
  have short := (w216309 S a').dist_le_mul x.1 x'
  rw [w875469 ha ha', NNReal.coe_one, one_mul] at short
  change dist (S.w179099 a' x.1) x.1 < ε
  linarith [dist_triangle_right (S.w179099 a' x.1) x.1 x']
theorem w601312 : Dense (⋃ a, S.v832321 a) := fun x =>
  mem_closure_of_tendsto (S.w477780 x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.w396231 a x.1 x.2⟩)
end v232698

end w357961.w075803
