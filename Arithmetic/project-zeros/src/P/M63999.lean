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
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, w903466 (X i)] {s : I → ℝ}
theorem w583894 (a : ℝ≥0) (x : w857404 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h := w903466.w889675 a (x.val i)
  simp only [w903466.w225675] at h
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def w132716 (a : ℝ≥0) (x : w857404 𝒰 X (fun _ => 0) s) : w857404 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, w583894 a x⟩
private theorem w806309 (a : ℝ≥0) (x y : w857404 𝒰 X (fun _ => 0) s) :
    dist (mk (w132716 a x)) (mk (w132716 a y)) = a * dist (mk x) (mk y) := by
  refine tendsto_nhds_unique (w844922 _ _) (((w844922 x y).const_mul (a : ℝ)).congr
    fun i => ?_)
  show _ = |s i| * dist (a • x.val i) (a • y.val i)
  rw [w903466.v039638]
  ring
theorem w270343 (a : ℝ≥0) (x y : w857404 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (w132716 a x) = mk (w132716 a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  rw [← dist_eq_zero, w806309, hxy, dist_self, mul_zero]
def smul (a : ℝ≥0) : w758492 𝒰 X (fun _ => 0) s → w758492 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (w132716 a x)) (w270343 a)
def v665726 : w758492 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem w471925 (x : w758492 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := v011895 x
  show mk (w132716 1 x) = mk x
  exact v767143 (Eventually.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem w002774 (a b : ℝ≥0) (x : w758492 𝒰 X (fun _ => 0) s) :
    smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := v011895 x
  show mk (w132716 (a * b) x) = mk (w132716 a (w132716 b x))
  exact v767143 (Eventually.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : w758492 𝒰 X (fun _ => 0) s) : smul 0 x = v665726 := by
  obtain ⟨x, rfl⟩ := v011895 x
  show mk (w132716 0 x) = mk ⟨fun _ => 0, 0, by simp⟩
  exact v767143 (Eventually.of_forall fun i => w903466.zero_smul' (x.val i))
theorem w889043 (a : ℝ≥0) (x y : w758492 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := v011895 x
  obtain ⟨y, rfl⟩ := v011895 y
  exact w806309 a x y
theorem w945296 (a b : ℝ≥0) (x : w758492 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x v665726 := by
  obtain ⟨x, rfl⟩ := v011895 x
  refine tendsto_nhds_unique (w844922 (w132716 a x) (w132716 b x))
    (((w844922 x ⟨fun _ => 0, 0, by simp⟩).const_mul _).congr fun i => ?_)
  show |(a:ℝ) - b| * (|s i| * dist (x.val i) 0) = |s i| * dist (a • x.val i) (b • x.val i)
  rw [w903466.w373261]
  ring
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
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, w903466 (X i)] {s : I → ℝ}
open w903466
theorem v691370 (a : ℝ≥0) (x : w857404 𝒰 X (fun _ => 0) s) : a • mk x = mk (w132716 a x) := rfl
theorem v974325 : (0 : w758492 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem w795797 (x : w857404 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * w225675 (x.val i)) 𝒰 (𝓝 (w225675 (mk x))) := by
  simp only [w225675]
  rw [v974325]
  exact w844922 x _
theorem w826453 (x y : w857404 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * w530770 (x.val i) (y.val i)) 𝒰 (𝓝 (w530770 (mk x) (mk y))) := by
  have h := ((((w795797 x).pow 2).add ((w795797 y).pow 2)).sub
    ((w844922 x y).pow 2)).div_const 2
  refine h.congr fun i => ?_
  simp only [w530770, mul_pow, sq_abs]
  ring
theorem w935435 [∀ i, v767560 (X i)] (x y : w857404 𝒰 X (fun _ => 0) s) :
    ∃ z : w857404 𝒰 X (fun _ => 0) s,
      (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨m, hm⟩ := w838677 x y ht
  refine ⟨w132716 2 m, fun i => ?_, ?_⟩
  · show (2 : ℝ≥0) • m.val i = (2 : ℝ≥0) • v767560.w281695 (x.val i) (y.val i) (1 / 2)
    rw [hm]
  · show (2 : ℝ≥0) • v767560.w281695 (mk x) (mk y) (1 / 2) = mk (w132716 2 m)
    rw [w428362 x y m ht hm]
    rfl
end w758492

end w357961
