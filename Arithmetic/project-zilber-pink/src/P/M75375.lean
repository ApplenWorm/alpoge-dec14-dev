module

public import P.M96269
public import P.M17602

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R] {M N P : w322504.{u} R}
open w903466
section w568926
variable (φ : M.tov747052.Hom N.tov747052) (h : ∀ A : M.Sub Unit, w553964 (M := N) (φ.app Unit A) = w553964 A)
@[simp] theorem w829031 (x : M.F) (a : ℝ) : (w842033 φ h x).step a = φ.app Unit (x.step a) := rfl
theorem w483992 : Isometry (w842033 φ h) :=
  w560912.w371787 _ h φ.w922136 φ.w102243
theorem w127528 (x y : M.F) : w842033 φ h (x ⊞₂ y) = w842033 φ h x ⊞₂ w842033 φ h y :=
  w560912.w464533 _ h _ φ.w102243 x y
theorem w919229 (t : ℝ≥0) (x : M.F) : w842033 φ h (t • x) = t • w842033 φ h x :=
  w560912.w903514 _ h _ t x
theorem w608777 : w842033 φ h 0 = 0 :=
  w560912.w200962 _ h _
theorem w948989 (x y : M.F) : w530770 (w842033 φ h x) (w842033 φ h y) = w530770 x y :=
  w560912.w008466 _ h _ φ.w102243 x y
theorem w186187 (x : M.F) : (w842033 φ h x).v008408 = x.v008408 :=
  w560912.w311355 _ h _ x
theorem w612431 (A : ℝ≥0) (x : M.F) : w842033 φ h (x.v311397 A) = (w842033 φ h x).v311397 A :=
  w560912.w444383 _ h _ A x
theorem w253856 {x x' : M.F} (e : w560912.w880964 x x') : w560912.w880964 (w842033 φ h x) (w842033 φ h x') :=
  e.v470658 _ h _ <| (w483992 φ h).dist_eq x x'
end w568926

structure w696799 (G : Type) [Group G] (M : w322504.{u} R) extends v747052.w696799 G M.tov747052 where
  w553964 : ∀ g ι [Fintype ι] (S : M.Sub ι), w322504.w553964 (M := M) ((hom g).app ι S) = w322504.w553964 S
namespace w696799
variable {G : Type} [Group G] (a : w696799 G M)
theorem w880008 (g : G) : w289513 (a.hom g) := a.w553964 g
def w392085 (g : G) (x : M.F) : M.F := w842033 (a.hom g) (a.w553964 g Unit) x
@[simp] theorem w120855 (g : G) (x : M.F) (c : ℝ) :
    (a.w392085 g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem w312175 (x : M.F) : a.w392085 1 x = x :=
  w560912.ext <| funext fun _ => a.one Unit _
theorem w444935 (g h : G) (x : M.F) : a.w392085 (g * h) x = a.w392085 g (a.w392085 h x) :=
  w560912.ext <| funext fun _ => a.mul g h Unit _
@[reducible] def v670625 : MulAction G M.F where
  smul := a.w392085
  one_smul := a.w312175
  mul_smul := a.w444935
theorem w939713 (g : G) (x y : M.F) : a.w392085 g (x ⊞₂ y) = a.w392085 g x ⊞₂ a.w392085 g y :=
  w127528 _ _ x y
theorem w401747 (g : G) : a.w392085 g 0 = 0 :=
  w608777 _ _
def v663963 {H : Type} [Group H] (f : H →* G) : w696799 H M := ⟨a.tow696799.v663963 f, fun h => a.w553964 (f h)⟩
@[simp] theorem w358113 {H : Type} [Group H] (f : H →* G) (h : H) (x : M.F) :
    (a.v663963 f).w392085 h x = a.w392085 (f h) x := rfl
end w696799
end w322504

end w357961
