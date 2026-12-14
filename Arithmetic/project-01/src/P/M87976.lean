import P.M39739
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185
theorem w700089 : w042025 → w206557 := by
  intro o σ J J' _ _ D hD p U G G' P hc y hy
  obtain ⟨-, h1, h2⟩ := hD (G' y) (o.w803503 _ _ _ _ 0 0 J' U G' hc.top y hy)
  have t := (h2 (G y) (P y) (hc.patch y hy)).1.1
  obtain ⟨b, -, ι, fr, -, h⟩ := h1 _ rfl
  obtain ⟨-, w538570, -, w413218, w225275⟩ := o.w774718 _ _ D.𝒢 _ (D.K (G' y)) _ t
  obtain ⟨-, -, -, -, -, -, -, w844132, -, -, w021248⟩ := o.w399263 _ _ ((o.w254642 _ _ D.𝒢 _).2 (D.K (G' y))).1 _ b fr
  refine ⟨(o.w969087 _ _ D.𝒢 _ (D.K (G' y)) _ t).1, ?_⟩
  rw [v858917, h (P y) 0 _ (fun i => i.elim0) fun i => i.elim0, LinearIsometry.norm_map, ← w225275, ← Completion.norm_coe ((D.K (G' y)).top _),
    ← (w844132 _).2.1 (w021248 _ w538570 w413218), v827334.v500975, List.ofFn_zero, List.map_nil, List.prod_nil, one_mulVec]
  exact EuclideanSpace.norm_sq_eq _

end w675311.w776185
