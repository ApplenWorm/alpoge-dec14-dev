module

public import P.M48605
import P.M09177

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem w442421 {ι κ : Type} (t : Matrix κ ι ℤ) : (w837720 K t).map (algebraMap K K') = w837720 K' t := by
  ext k i
  simp

namespace w322504.BaseChange
variable {M : w322504.{0} K} {N : w322504.{0} K'} (B : w322504.BaseChange M N) {ι : Type} [Fintype ι]

private def v121985 (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem w986880 (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [w903916, w919496.rel, w230914, ← InfHomClass.map_inf, B.w694423]
end w322504.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem w058570.w858931 (A : w058570 K) {N : w322504.{0} K'} (B : w322504.BaseChange A.M N)
    {b : w322504.w696799 (w354531 v642603) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.v660065 N (B.v121985 Unit) b where
  w553964 := B.w694423 Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.w694423 Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (w142571.w849374 (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem v760493.v230108 {A : w058570 ℚ} {T : v556251} {b : w530795 A.M T} (r : v760493 A b K) :
    Nonempty (v760493 A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.w332460 (K' := K')
  obtain ⟨a, ha⟩ := B.w677320 ⟨r.res.act, r.res.w610832⟩
  refine ⟨{ res := (r.res.w858931 B fun g => ha g Unit).v452872
            red := (B.v121985 _).comp r.red
            w884336 S := (B.w694423 _ _).trans (r.w884336 S)
            w391139 x c hx := congrArg (B.app Unit) (r.w391139 x c hx)
            w009409 g ι _ S := (congrArg (B.app ι) (r.w009409 g ι S)).trans (ha g ι _).symm
            w099784 S S' := (congrArg (B.app _) (r.w099784 S S')).trans (B.w077665 _ _)
            w738573 t S := ?_ }⟩
  obtain ⟨le, rel⟩ := r.w738573 t S
  have e := B.w169061 (w837720 K t) (r.red S)
  rw [w442421] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.w986880 _ _).trans_le rel)⟩

end w357961
