module

public import P.M24813
public import P.M87874
public import P.M18360

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w219305
open v747052 v747052.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

open Classical in
def w190780 (μ : Type) (t : Matrix κ ι R) : Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix μ μ R)

omit [Fintype κ] in
theorem w525049 {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ] (t : Matrix κ ι R)
    (x : ι × μ → W) (k : κ) (m : μ) : v089970 W (w190780 μ t) x (k, m) = v089970 W t (fun i => x (i, m)) k := by
  classical
  simp [w190780, w830422, Fintype.sum_prod_type, Matrix.one_apply]

section w036615
variable {M N : v747052.{u} R}
def w683382 (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.v361912 Y).v663963 (w996693 R fun p : ι × J => (p.1, (), p.2))

theorem w552810 {Y : J → M.Sub ι} {x} : x ∈ (w683382 Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  w336600.trans v089462

theorem w915278 {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : w683382 Y ≤ w683382 Z := v698166 _ (v571246 h)

theorem w297559 (Y Z : J → M.Sub ι) : w683382 (fun j => Y j ⊓ Z j) = w683382 Y ⊓ w683382 Z := by
  rw [w683382, w110780, Sub.v584414, w683382, w683382]

theorem w437535 (Y Z : J → M.Sub ι) : w683382 (fun j => Y j ⊔ Z j) = w683382 Y ⊔ w683382 Z := by
  refine le_antisymm (fun x hx => ?_) (sup_le (w915278 fun _ => le_sup_left) (w915278 fun _ => le_sup_right))
  choose a ha b hb e using fun j => v041526.1 (w552810.1 hx j)
  exact v041526.2 ⟨fun p => a p.2.2 p.1, w552810.2 ha, fun p => b p.2.2 p.1, w552810.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem w876908 (U : J → M.Sub Unit) : (Sub.v361912 U).w581994 ι = w683382 fun j => (U j).pow ι :=
  w998530 fun x => by
    simp only [w538399, w552810, v998217]
    exact (forall_congr' fun _ => Sub.v089462).trans forall_comm

theorem w016018 (t : Matrix κ ι R) (Y : J → M.Sub κ) : w683382 (fun j => (Y j).v663963 t) =
    (w683382 Y).v663963 (w190780 (Unit × J) t) :=
  w998530 fun x => by simp only [w552810, Sub.v205885, w525049]

theorem w507480 (t : Matrix κ ι R) (Y : J → M.Sub ι) : w683382 (fun j => (Y j).map t) =
    (w683382 Y).map (w190780 (Unit × J) t) := by
  refine w998530 fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun j => Sub.v501117.1 (w552810.1 hy j)
    refine ⟨fun p => x p.2.2 p.1, w552810.2 hx, funext fun p => ?_⟩
    exact (w525049 t (fun p : ι × Unit × J => x p.2.2 p.1) p.1 p.2).trans (congrFun (e p.2.2) p.1)
  · rintro ⟨x, hx, rfl⟩
    exact w552810.2 fun j => ⟨_, w552810.1 hx j, funext fun k => (w525049 t x k ((), j)).symm⟩

theorem w156407 (φ : M.Hom N) (Y : J → M.Sub ι) : φ.app _ (w683382 Y) = w683382 fun j => φ.app ι (Y j) := by
  rw [w683382, φ.w884161, φ.w683917, w683382]

def v105279 (X : M.Sub (ι × Unit)) : M.Sub ι := X.v663963 (w996693 R Prod.fst)

theorem w153306 {X : M.Sub (ι × Unit)} {x} : x ∈ (v105279 X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := w336600

theorem w108510 {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : v105279 X ≤ v105279 Y := v698166 _ h

theorem v759385 (X Y : M.Sub (ι × Unit)) : v105279 (X ⊓ Y) = v105279 X ⊓ v105279 Y := Sub.v584414 _ X Y

theorem v995282 (X Y : M.Sub (ι × Unit)) : v105279 (X ⊔ Y) = v105279 X ⊔ v105279 Y := by
  refine le_antisymm (fun x hx => ?_) (sup_le (w108510 le_sup_left) (w108510 le_sup_right))
  obtain ⟨a, ha, b, hb, e⟩ := v041526.1 (w153306.1 hx)
  exact v041526.2 ⟨fun i => a (i, ()), w153306.2 ha, fun i => b (i, ()), w153306.2 hb,
    funext fun i => congrFun e (i, ())⟩

theorem w772471 (U : M.Sub Unit) : v105279 (U.w581994 ι) = U.pow ι :=
  w998530 fun x => by simp only [w153306, w538399, v998217]

theorem w792333 (S : M.Sub ι) : v105279 (S.v663963 (w996693 R fun i => (i, ()))) = S :=
  w998530 fun _ => w153306.trans w336600

theorem w923115 (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    v105279 (X.v663963 (w190780 Unit t)) = (v105279 X).v663963 t :=
  w998530 fun x => by
    rw [w153306, Sub.v205885, Sub.v205885, w153306]
    exact iff_of_eq (congrArg (· ∈ X.1) (funext fun p => w525049 t _ p.1 p.2))

theorem v224109 (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    v105279 (X.map (w190780 Unit t)) = (v105279 X).map t := by
  refine w998530 fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := Sub.v501117.1 (w153306.1 hy)
    exact ⟨fun i => x (i, ()), w153306.2 hx, funext fun k => (w525049 t x k ()).symm.trans (congrFun e (k, ()))⟩
  · rintro ⟨x, hx, rfl⟩
    exact w153306.2 ⟨_, w153306.1 hx, funext fun p => w525049 t _ p.1 p.2⟩
end w036615

section w674033
open w322504
variable {M : w322504.{u} R}

theorem w352154 (Y : J → M.Sub ι) : w553964 (M := M) (w683382 Y) = ∑ j, w553964 (Y j) :=
  (w423731 ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) _).trans (w476142 Y)

theorem w496739 (X : M.Sub (ι × Unit)) : w553964 (M := M) (v105279 X) = w553964 X := w423731 (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem w558261 (S : (M.tow961244.v728589 A B hBA h).Sub ι) : B.w581994 ι ≤ w961244.lift S :=
  w961244.v693254.symm.trans_le (w961244.v391976.2 bot_le)

theorem w498844 (S : (M.tow961244.v728589 A B hBA h).Sub ι) : w961244.lift S ≤ A.w581994 ι :=
  (w961244.v391976.2 le_top).trans_eq w961244.v377980

theorem v205547 (t : Matrix J ι R) (S : (M.tow961244.v728589 A B hBA h).Sub ι) :
    w961244.lift (S.map t : (M.tow961244.v728589 A B hBA h).Sub J) = (w961244.lift S).map (w190780 κ t) ⊔ B.w581994 J := w961244.v205547 t S

theorem w659900 (t : Matrix J ι R) (S : (M.tow961244.v728589 A B hBA h).Sub J) :
    w961244.lift (S.v663963 t : (M.tow961244.v728589 A B hBA h).Sub ι) = (w961244.lift S).v663963 (w190780 κ t) ⊓ A.w581994 ι :=
  w961244.w659900 t S

theorem w520882 (S : (M.tow961244.v728589 A B hBA h).Sub ι) :
    w553964 S = w553964 (M := M) (w961244.lift S) - w553964 (M := M) (B.w581994 ι) :=
  (w961244.w262762 S).trans (w462199 (w558261 S))
end w674033
end w219305

end w357961
