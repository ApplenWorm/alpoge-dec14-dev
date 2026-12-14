module

public import P.M53721
import P.M00191
import P.M05780
import P.M00243
import P.M69555
import P.M24769

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace v359527

private theorem w288729 (Z : v359527) {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) (β β' : ℝ) :
    Z.J (w911996.v224196 x β x' β') = ((Z.F x).v933416 β ⊔ (Z.F x').v933416 β').v463997 := by
  have units : w803745 (w911996.v224196 x β x' β').v := (w911996.w372783 hx hx' β β').2
  rw [← Z.rep.deg _ (w911996.w372783 hx hx' β β'), w694990, w076941 Z.rep.mass units]
  refine congrArg _ (w560912.ext (funext fun b => ?_))
  rw [w051043, w828466, v747052.Sub.w824857]
  exact congrArg₂ _ (v747052.Sub.w872269 _) (v747052.Sub.w872269 _)

namespace v349236
variable {Z : v359527} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.v349236 ℓ)
include hℓ

private theorem w246291 {x : w142571 v642603} (hx : x.v818032) : D.w546284.w945424 (Z.F x) (D.R.U x) := by
  simpa only [w530795.w945424, D.w820058 x _ hx] using
    D.R.w807556 w982588 (Z.model.w025881 hℓ).w727006 (Z.w344248 hℓ D.R) hx

private theorem w767111 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) (β β' : ℝ) :
    D.R.T.tow738040.w907786 (D.R.T.w857491 (-β) (D.R.U x) ⊔ D.R.T.w857491 (-β') (D.R.U x')) =
      ((Z.F x).v933416 β ⊔ (Z.F x').v933416 β').v463997 := by
  rw [← Z.w288729 hx hx', Z.model.w727006.w893381 hx hx', ← Z.w845403 hℓ D.R hx hx',
    ← (Z.model.w025881 hℓ).w727006.w893381 hx hx', ← D.R.value _ (w911996.w372783 hx hx' β β'), v747052.Sub.w824857]
  exact congrArg _ (congrArg₂ _ (v747052.Sub.w872269 _).symm (v747052.Sub.w872269 _).symm)

private theorem w363544 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) (b b' t : ℝ) :
    D.w546284.w199037 ((Z.F x).step b ⊔ (Z.F x').step b') ≤ D.R.w025756 x b t ⊔ D.R.w025756 x' b' t := by
  have pos := Real.exp_pos t
  have plus : ∀ {y : w142571 v642603}, y.v818032 → (y.v563462 (Real.exp t)).v818032 := fun hy => w982588.scale hy pos
  have step : ∀ {y : w142571 v642603}, y.v818032 → ∀ a,
      ((Z.F (y.v563462 (Real.exp t))).v933416 (-(Real.exp t * a))).step 0 = (Z.F y).step a := fun {y} hy a => by
    have ne : (⟨Real.exp t, pos.le⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 pos.ne'
    have scale : Z.F (y.v563462 (Real.exp t)) = _ := Z.rep.w414092 w982588 Z.model hy ne
    rw [w560912.w328518, scale, w560912.w927538 ne, zero_sub, neg_neg]
    exact congrArg _ (mul_div_cancel_left₀ a pos.ne')
  have le := ((D.w246291 hℓ (plus hx)).v933416 (-(Real.exp t * b))).w323494 Z.rep.mass
    ((D.w246291 hℓ (plus hx')).v933416 (-(Real.exp t * b'))) (D.w767111 hℓ (plus hx) (plus hx') _ _).ge
  rwa [step hx, step hx', neg_neg, neg_neg, inf_comm _ D.R.T.o, inf_comm _ D.R.T.o] at le

private theorem w492868 {x : w142571 v642603} (hx : x.v818032) (b φ : ℝ) :
    D.R.T.tow924590.w623087 atTop (D.R.w025756 x b) fun _ => D.R.T.w247121 φ (D.R.w617739 x b) := by
  refine (v556251.w281191 (fun t => (D.R.T.C Unit).inf_mem ?_ (D.R.T.w647272 _ _ (D.R.mem _ ?_)))
    (D.R.w094537 w982588 (Z.model.w025881 hℓ).w727006 (Z.w344248 hℓ D.R) hx b)).2 φ
  · exact D.R.U_zero ▸ D.R.mem _ w982588.zero
  · exact w982588.scale hx (Real.exp_pos t)

theorem w984169 {x x' : w142571 v642603} (hx : x.v818032) (hx' : x'.v818032) (b b' : ℝ) :
    D.w546284.w199037 ((Z.F x).step b ⊔ (Z.F x').step b') =
      D.w546284.w199037 ((Z.F x).step b) ⊔ D.w546284.w199037 ((Z.F x').step b') := by
  have mem : ∀ S : Z.M.Sub Unit, D.w546284.w199037 S ∈ D.R.T.C Unit := fun S => (D.w546284.pure S).1.1
  refine le_antisymm (v556251.w733473 (mem _) ((D.R.T.C _).sup_mem (mem _) (mem _)) fun φ => ?_)
    (D.w546284.w199037.mono.le_map_sup _ _)
  rw [D.w820058 x b hx, D.w820058 x' b' hx', v556251.w247121, sup_sup_distrib_right]
  exact D.R.T.tow961244.w105734 (((D.w492868 hℓ hx b φ).v479243 (D.w492868 hℓ hx' b' φ)).mono
    (.of_forall (D.w363544 hℓ hx hx' b b')) (.of_forall fun _ => le_rfl))

theorem w133243 {m : ℕ} (c : w895936 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → w142571 v642603) (a : κ → ℝ) (h : ∀ i j, (x i j).w892331 (c.I j)) :
    D.R.T.v857391 (v747052.Sub.v814383 v fun i => D.R.w617739 (c.pow (x i)) (a i)) =
      D.R.T.v857391 (v747052.Sub.v814383 v fun i => D.R.w617739 (w142571.w849374 (List.ofFn (x i))) (a i)) := by
  have key := D.R.w012813 w982588 (Z.model.w025881 hℓ).w727006 (Z.w344248 hℓ D.R)
    (w568087 := {y : Fin m → w142571 v642603 // ∀ j, (y j).w892331 (c.I j)}) (fun y => w142571.w849374 (List.ofFn y.1))
    (fun y => c.pow y.1) (fun y => (c.w908295 y.2).2) (fun y => (c.w908295 y.2).1)
    ⟨⟨fun _ => w142571.v665726, fun _ => w142571.w413883⟩, c.v538153.2, c.v538153.1⟩ 1 one_pos
    (fun v y ξ β hξ w573381 => by
      simpa only [one_mul, (c.w266082 (hξ _) _).1, (c.w266082 (hξ _) _).2] using
        Z.w455826 ℓ hℓ c v (fun i j => ((y i).1 j).v563462 (ξ i)) β w573381 fun i j => ((y i).2 j).v563462 (hξ i))
    v (fun i => ⟨x i, h i⟩) a zero_le_one
  simp only [one_mul] at key
  exact key
end v349236
end v359527

end w357961
