import P.M27980
import P.M21712
import P.M58991

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w903466

section w308069
variable {T : v556251} {Γ : Type} [Group Γ] (a : T.w696799 Γ) (g : Γ)

theorem w981729 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.w605439 (a.app g S) (a.app g n) = T.w605439 S n := by
  unfold v556251.w605439
  congr 1
  funext φ
  simp only [v747052.Sub.w972527]
  have hp : T.w857491 (-φ) S ∈ T.C Unit := T.w647272 _ _ hS
  have hi : n ⊓ T.w857491 (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.w857491 g (-φ) S hS, ← a.v467638 g hn hp]
  unfold v556251.v498322
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]

theorem w038020 {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.v906890 g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

end w308069

theorem w953692 (A : v746865) (q : Nat.Primes) (S : A.M.Sub Unit) : A.w199037 q S ∈ (A.pl q).T.C Unit :=
  (A.w087250 q S).1.1

theorem w683485 (A : v746865) (q : Nat.Primes) (g : w354531 v642603) (n : A.X q) (S : A.M.Sub Unit) :
    A.w689796 q (w362792 A g S) (g • n) = A.w689796 q S n := by
  unfold v746865.w689796 w362792
  rw [← A.w378212 q g Unit S]
  exact w981729 (A.w167406 q) g (w953692 A q S) ((A.pl q).T.w455080 Unit n.pt.2)

theorem w885042 (A : v746865) (q : Nat.Primes) (g : w354531 v642603) (y z : A.M.F) :
    A.v345744 q (A.tow058570.v481252 g y) (A.tow058570.v481252 g z) = A.v345744 q y z := by
  unfold v746865.v345744
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.tow058570.w648701]
  simp only [w058570.w372066, ← map_inf, ← A.w378212 q g Unit]
  have h := w038020 (A.w167406 q) g s (fun a => A.w199037 q (y.step a ⊓ z.step (c - a))) fun a =>
      w953692 A q _
  rw [h.1, (A.w167406 q).rel g _ (w953692 A q _) _ h.2]

theorem w549003 : v999912 := by
  intro A d q g n
  refine ⟨fun S => w683485 A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z =>
      w885042 A q g y z⟩
  · unfold w389865
    rw [w683485, w362792, d.act g S hS]
  · unfold w781854
    rw [d.w316874 g hy, (A.w504797 q g y y n).2]

end w439130.E.v307400
