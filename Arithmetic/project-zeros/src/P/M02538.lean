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

private theorem w442421 {ι κ : Type} (t : Matrix κ ι ℤ) : (w837720 K t).map (algebraMap K K') = w837720 K' t :=
  Matrix.ext fun i j => map_intCast (algebraMap K K') (t i j)

namespace w322504.BaseChange
variable {M : w322504.{0} K} {N : w322504.{0} K'} (B : w322504.BaseChange M N) {ι : Type} [Fintype ι]

private theorem w986880 (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  refine (ENNReal.toReal_eq_toReal_iff' (w322504.w306537 _ _) (w322504.w306537 _ _)).1 ?_
  rw [w322504.w377411, w322504.w377411]
  show val (B.app ι S) - val (B.app ι S ⊓ B.app ι S') = val S - val (S ⊓ S')
  rw [← InfHomClass.map_inf]
  exact congrArg₂ (· - ·) (B.w694423 ι S) (B.w694423 ι _)

end w322504.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem w108783 (A : w058570 K) {N : w322504.{0} K'} (B : w322504.BaseChange A.M N)
    {b : w322504.w696799 (w354531 v642603) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.v660065 N ⟨B.app Unit, OrderHomClass.mono _⟩ b where
  w553964 := B.w694423 Unit
  top := TopHomClass.map_top (B.app Unit)
  act := hb
  pair := fun _ _ _ _ _ _ =>
    (congrArg val (InfHomClass.map_inf (B.app Unit) _ _)).symm.trans (B.w694423 Unit _)
  power := by
    intro m c ρ κ _ _ v x a hx
    exact B.congr (fun i => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (w142571.w849374 (List.ofFn (x i)))).step (a i))
      (fun t a' => A.power c t (fun j => x (a' j)) (fun j => a (a' j)) fun j => hx (a' j)) v id

theorem v760493.v230108 {A : w058570 ℚ} {T : v556251} {b : w530795 A.M T} (r : v760493 A b K) :
    Nonempty (v760493 A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := w322504.w332460 (K' := K') r.res.M
  obtain ⟨b', hb'⟩ := B.w677320 ⟨r.res.act, r.res.w610832⟩
  have h := w108783 r.res B (b := b') fun g S => hb' g Unit S
  have e : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : r.res.M.Sub ι),
      (B.app ι X).map (w837720 K' t) = B.app κ (X.map (w837720 K t)) := fun t X => by
    rw [B.w169061, w442421]
  exact ⟨{ res := h.v452872
           red := fun {ι} _ => ⟨fun S => B.app ι (r.red S), fun _ _ hS => OrderHomClass.mono _ (r.red.monotone hS)⟩
           w884336 := fun S => (B.w694423 _ _).trans (r.w884336 S)
           w391139 := fun x a hx => (congrArg (B.app Unit) (r.w391139 x a hx)).trans (w560912.w040377
             (⟨B.app Unit, OrderHomClass.mono _⟩ : _ →o _) h.w553964 h.top (r.res.F x) a).symm
           w009409 := fun g ι _ S => (congrArg (B.app ι) (r.w009409 g ι S)).trans (hb' g ι _).symm
           w099784 := fun S S' => (congrArg (B.app _) (r.w099784 S S')).trans (B.w077665 _ _)
           w738573 := fun t S =>
             ⟨(e t (r.red S)).trans_le (OrderHomClass.mono _ (r.w738573 t S).1),
              ((congrArg (N.rel (B.app _ (r.red (S.map (w837720 ℚ t))))) (e t (r.red S))).trans
                (B.w986880 _ _)).trans_le (r.w738573 t S).2⟩ }⟩

end w357961
