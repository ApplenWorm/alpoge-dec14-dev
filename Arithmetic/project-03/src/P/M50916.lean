module

public import P.M48605
import P.M54380
import P.M09177
import P.M87874

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

namespace w530795
variable {M : w322504.{0} ℚ} {T : v556251} (b : w530795 M T) {K : Type} [Field K] (r : T.w507421 K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def v040221 : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.w199037

private theorem v509008 (S : M.Sub ι) : b.w199037 S ∈ T.C ι := (b.pure S).1.1
private theorem w665029 (S : M.Sub ι) : b.w199037 S ≤ T.o.pow ι := (b.pure S).1.2.1

private theorem w575364 (S : M.Sub ι) : w322504.w553964 (b.v040221 r S) = w322504.w553964 S :=
  (r.w640717 _ (b.v509008 S) (b.w665029 S)).trans (b.pure S).2

private theorem w099784 (S : M.Sub ι) (S' : M.Sub κ) :
    b.v040221 r (S.w530411 S' : M.Sub (ι ⊕ κ)) = (b.v040221 r S).w530411 (b.v040221 r S') :=
  (congrArg r.ρ (b.w530411 S S')).trans (r.w734335 _ (b.v509008 S) (b.w665029 S) _ (b.v509008 S') (b.w665029 S'))

private theorem w738573 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.v040221 r S).map (w837720 K t) ≤ b.v040221 r (S.map (w837720 ℚ t)) ∧
    r.M.rel (b.v040221 r (S.map (w837720 ℚ t))) ((b.v040221 r S).map (w837720 K t)) ≤
      T.rel (b.w199037 (S.map (w837720 ℚ t))) ((b.w199037 S).map t) := by
  have e : (b.v040221 r S).map (w837720 K t) = r.ρ ((b.w199037 S).map t) := (r.w271187 t _ (b.v509008 S) (b.w665029 S)).symm
  rw [e]
  refine ⟨r.ρ.mono (b.map t S), ?_⟩
  exact (r.w666669 (b.v509008 _) (b.w665029 _) (T.w944867 t _ (b.v509008 S)) ((b.map t S).trans (b.w665029 _))).trans_le
    (T.w895721 _ le_sup_left)

private theorem w741772 {S S' : M.Sub ι} (h : b.w199037 (S ⊔ S') = b.w199037 S ⊔ b.w199037 S') :
    w322504.w553964 (b.v040221 r S ⊓ b.v040221 r S') = w322504.w553964 (S ⊓ S') := by
  have sup : b.v040221 r (S ⊔ S') = b.v040221 r S ⊔ b.v040221 r S' :=
    (congrArg r.ρ h).trans (r.w195692 _ (b.v509008 S) (b.w665029 S) _ (b.v509008 S') (b.w665029 S'))
  have mod := w322504.w863387 (b.v040221 r S) (b.v040221 r S')
  rw [← sup, b.w575364, b.w575364, b.w575364] at mod
  linarith [w322504.w863387 S S']

private theorem w368517 (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    w322504.w553964 (M := r.M) (⨆ i, v747052.Sub.v345744 (fun j => w837720 K v j i) (b.v040221 r (U i))) =
      T.v857391 (v747052.Sub.v814383 v fun i => b.w199037 (U i)) := by
  have mem := v556251.w603950 v fun i => b.v509008 (U i)
  have le : (v747052.Sub.v814383 v fun i => b.w199037 (U i)) ≤ T.o.pow ι := Finset.sup_le fun i _ =>
    (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.w665029 _)
  rw [← r.w640717 _ mem le, r.w722569 v fun i => ⟨b.v509008 _, b.w665029 _⟩, w322504.w497050]
  rfl
end w530795

namespace v359527.v349236
variable {Z : v359527} {P : ℕ} [hP : Fact P.Prime] (D : Z.v349236 P) (r : D.R.T.w507421 (ZMod P))

private theorem v735729 {a : w322504.w696799 (w354531 v642603) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.w546284.v040221 r S) = D.w546284.v040221 r ((Z.w554418.act.hom g).app Unit S)) :
    Z.w554418.v660065 r.M (D.w546284.v040221 r) a where
  w553964 := D.w546284.w575364 r
  top := (congrArg r.ρ (D.w546284.w557385 Z.rep.mass)).trans r.w492905
  act := ha
  pair _ _ hx hx' β β' := D.w546284.w741772 r (D.w984169 hP.out hx hx' β β')
  power c _ _ _ _ v x β hx := by
    obtain ⟨w, rfl⟩ : ∃ w, w837720 (ZMod P) w = v :=
      ⟨fun j i => (ZMod.intCast_surjective (v j i)).choose,
        Matrix.ext fun j i => (ZMod.intCast_surjective (v j i)).choose_spec⟩
    refine (D.w546284.w368517 r w _).trans (Eq.trans ?_ (D.w546284.w368517 r w _).symm)
    have pow := fun i => D.w820058 _ (β i) (c.w908295 (hx i)).1
    have sum := fun i => D.w820058 _ (β i) (c.w908295 (hx i)).2
    exact (congrArg (fun V => D.R.T.v857391 (v747052.Sub.v814383 w V)) (funext pow)).trans
      ((D.w133243 hP.out c w x β hx).trans (congrArg (fun V => D.R.T.v857391 (v747052.Sub.v814383 w V)) (funext sum)).symm)

theorem w683437 : Nonempty (v760493 Z.w554418 D.w546284 (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.w554955 P (D.w391798 hP.out)
  obtain ⟨a, w378797, w666030⟩ := r.w677320 ZMod.intCast_surjective D.act
  have act : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.w546284.v040221 r S) = D.w546284.v040221 r ((Z.w554418.act.hom g).app ι S) := fun g ι _ S =>
    (w666030 g ι _ (D.w546284.v509008 S) (D.w546284.w665029 S)).trans (congrArg r.ρ (D.w774904 hP.out g S))
  exact ⟨{ res := (D.v735729 r (a := ⟨a, w378797⟩) fun g => act g Unit).v452872
           red := D.w546284.v040221 r
           w884336 := D.w546284.w575364 r
           w391139 _ _ _ := rfl
           w009409 g ι _ S := (act g ι S).symm
           w099784 := D.w546284.w099784 r
           w738573 := D.w546284.w738573 r }⟩
end v359527.v349236

end w357961
