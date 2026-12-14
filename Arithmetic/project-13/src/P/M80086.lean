import P.M85545

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

private theorem w622805 {T : v556251} {Γ : Type} [Group Γ] (a : T.w696799 Γ) (g : Γ) {S n : T.Sub Unit}
    (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) : T.w605439 (a.app g S) (a.app g n) = T.w605439 S n := by
  unfold v556251.w605439
  congr 1
  funext φ
  have hX : n ⊓ T.w857491 (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn (T.w647272 _ _ hS)
  simp only [v747052.Sub.w972527]
  rw [← a.w857491 g _ S hS, ← a.v467638 g hn (T.w647272 _ _ hS)]
  unfold v556251.v498322
  rw [a.rel g _ hX S hS, a.rel g S hS _ hX]

private theorem w595465 (A : v166225) (q : Nat.Primes) (g : w354531) (T : A.M.Sub Unit) (n : A.X q) :
    A.B.w689796 q (A.w362792 g T) (g • n) = A.B.w689796 q T n := by
  unfold w585747.w689796
  rw [← A.B.w378212 q g Unit T]
  exact w622805 (A.B.w167406 q) g (A.B.w087250 q T).1.1 ((A.v132842 q).T.w455080 _ n.pt.2)

theorem w281461 : w330469 := by
  intro A q g n
  refine ⟨fun T hT => ?_, fun y hy => ?_⟩
  · rw [v166225.w389865, v166225.w389865, A.w241300 g hT, w595465]
  · rw [v166225.w781854, v166225.w781854]
    change A.D (A.tow058570.v481252 g y) - Real.log q * (A.v132842 q).b (A.tow058570.v481252 g y) (g • n) = _
    rw [A.w316874 g hy, (A.w504797 q g y y n).2]

end w439130.w906888.v602443
