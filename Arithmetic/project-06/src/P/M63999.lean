module

public import P.M87442
public import P.M10674

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w758492
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, w903466 (X i)] {s : I → ℝ}
theorem w583894 (a : ℝ≥0) (x : w857404 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h : dist (a • x.val i) 0 = a * dist (x.val i) 0 := w903466.w889675 a (x.val i)
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def w132716 (a : ℝ≥0) (x : w857404 𝒰 X (fun _ => 0) s) : w857404 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, w583894 a x⟩
private theorem w806309 (a : ℝ≥0) (x y : w857404 𝒰 X (fun _ => 0) s) :
    dist (mk (w132716 a x)) (mk (w132716 a y)) = a * dist (mk x) (mk y) :=
  tendsto_nhds_unique (w844922 _ _) (((w844922 x y).const_mul (a : ℝ)).congr fun i => by
    simp only [w132716, w903466.v039638]; ring)
theorem w270343 (a : ℝ≥0) (x y : w857404 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (w132716 a x) = mk (w132716 a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  exact eq_of_dist_eq_zero (by rw [w806309, hxy, dist_self, mul_zero])
def smul (a : ℝ≥0) : w758492 𝒰 X (fun _ => 0) s → w758492 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (w132716 a x)) (w270343 a)
def v665726 : w758492 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem w471925 (x : w758492 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := v011895 x
  exact v767143 (.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem w002774 (a b : ℝ≥0) (x : w758492 𝒰 X (fun _ => 0) s) : smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := v011895 x
  exact v767143 (.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : w758492 𝒰 X (fun _ => 0) s) : smul 0 x = v665726 := by
  obtain ⟨x, rfl⟩ := v011895 x
  exact v767143 (.of_forall fun i => w903466.v720974 (x.val i))
theorem w889043 (a : ℝ≥0) (x y : w758492 𝒰 X (fun _ => 0) s) : dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := v011895 x
  obtain ⟨y, rfl⟩ := v011895 y
  exact w806309 a x y
theorem w945296 (a b : ℝ≥0) (x : w758492 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x v665726 := by
  obtain ⟨x, rfl⟩ := v011895 x
  exact tendsto_nhds_unique (w844922 (w132716 a x) (w132716 b x))
    (((w844922 x _).const_mul |(a:ℝ) - b|).congr fun i => by simp only [w132716, w903466.w373261]; ring)
end w758492
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, w903466 (X i)]
    (s : I → ℝ) : w903466 (w758492 𝒰 X (fun _ => 0) s) where
  zero := w758492.v665726
  smul := w758492.smul
  one_smul := w758492.w471925
  mul_smul := w758492.w002774
  zero_smul' := w758492.zero_smul'
  w889043 := w758492.w889043
  w373261 := w758492.w945296
namespace w758492
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, w903466 (X i)] {s : I → ℝ}
open w903466
theorem v691370 (a : ℝ≥0) (x : w857404 𝒰 X (fun _ => 0) s) : a • mk x = mk (w132716 a x) := rfl
theorem v974325 : (0 : w758492 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem w795797 (x : w857404 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * w225675 (x.val i)) 𝒰 (𝓝 (w225675 (mk x))) := w844922 x ⟨fun _ => 0, 0, by simp⟩
theorem w826453 (x y : w857404 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * w530770 (x.val i) (y.val i)) 𝒰 (𝓝 (w530770 (mk x) (mk y))) := by
  refine (((((w795797 x).pow 2).add ((w795797 y).pow 2)).sub ((w844922 x y).pow 2)).div_const 2).congr
    fun i => ?_
  simp only [w530770, mul_pow, sq_abs]
  ring
theorem w935435 [∀ i, v767560 (X i)] (x y : w857404 𝒰 X (fun _ => 0) s) :
    ∃ z : w857404 𝒰 X (fun _ => 0) s, (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  obtain ⟨m, hm⟩ := w838677 x y (t := 1 / 2) (by norm_num)
  refine ⟨w132716 2 m, fun i => congrArg ((2 : ℝ≥0) • ·) (hm i), ?_⟩
  rw [box, v767560.mid, w428362 x y m (by norm_num) hm, v691370]
end w758492

end w357961
