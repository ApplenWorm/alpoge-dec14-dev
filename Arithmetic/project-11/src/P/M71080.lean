import P.M12104
import P.M21712
import P.M58991
import P.M78307

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w403962.w620020
open w357961 w357961.v746865 w903466

section w308069
variable {T : v556251} {Γ : Type} [Group Γ] (a : T.w696799 Γ) (g : Γ)

private theorem w622805 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.w605439 (a.app g S) (a.app g n) = T.w605439 S n := by
  unfold v556251.w605439 v556251.v498322
  congr 1
  funext φ
  simp only [v747052.Sub.w972527]
  have hp := T.w647272 (-φ) _ hS
  have hi := (T.C Unit).inf_mem hn hp
  rw [← a.w857491 g (-φ) S hS, ← a.v467638 g hn hp, a.rel g _ hi _ hS, a.rel g _ hS _ hi]

private theorem w055983 {α : Type} (s : Finset α) (f : α → T.Sub Unit)
    (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨(a.v906890 g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

private theorem w328188 (φ : ℝ) {S : T.Sub Unit} (hS : S ∈ T.C Unit) :
    T.w247121 φ (a.app g S) = a.app g (T.w247121 φ S) := by
  unfold v556251.w247121
  rw [a.sup g _ hS _ (T.w647272 _ _ v556251.w909028), a.w103770]

end w308069

private theorem w479518 (A : v746865) (q : Nat.Primes) (S : A.M.Sub Unit) :
    A.w199037 q S ∈ (A.pl q).T.C Unit :=
  (A.w087250 q S).1.1

private theorem w783299 (A : v746865) (q : Nat.Primes) (g : w354531 v642603) (n : A.X q)
    (S : A.M.Sub Unit) : A.w689796 q (w861925 A g S) (g • n) = A.w689796 q S n := by
  unfold v746865.w689796 w861925
  rw [← A.w378212 q g Unit S]
  exact w622805 (A.w167406 q) g (w479518 A q S) ((A.pl q).T.w455080 Unit n.pt.2)

private theorem w506512 (A : v746865) (q : Nat.Primes) (g : w354531 v642603) (y z : A.M.F) :
    A.v345744 q (A.tow058570.v481252 g y) (A.tow058570.v481252 g z) = A.v345744 q y z := by
  unfold v746865.v345744
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.tow058570.w648701]
  simp only [w058570.w372066, ← map_inf, ← A.w378212 q g Unit]
  have h := w055983 (A.w167406 q) g s (fun a => A.w199037 q (y.step a ⊓ z.step (c - a)))
    fun _ => w479518 A q _
  rw [h.1, (A.w167406 q).rel g _ (w479518 A q _) _ h.2]

theorem w544116 : w729420 := by
  intro A d q g n
  refine ⟨w783299 A q g n, fun S hS => ?_, fun y hy => ?_, w506512 A q g⟩
  · rw [w653858, w653858, w783299, w861925, d.act g S hS]
  · rw [w680012, w680012, d.w316874 g hy, (A.w504797 q g y y n).2]

private theorem w282637 (A : v746865) (ℓ : Nat.Primes) (g : w354531 v642603) (φ : ℝ)
    (U U' : A.M.Sub Unit) :
    w927660.w903618 ℓ φ (w861925 A g U) (w861925 A g U') =
      w927660.w903618 ℓ φ U U' := by
  have hU' := w479518 A ℓ U'
  have hW : (A.pl ℓ).T.w247121 φ (A.w199037 ℓ U') ∈ (A.pl ℓ).T.C Unit :=
    ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.w647272 _ _ v556251.w909028)
  unfold w927660.w903618 w861925
  rw [← A.w378212 ℓ g Unit U, ← A.w378212 ℓ g Unit U', w328188 (A.w167406 ℓ) g φ hU',
    (A.w167406 ℓ).rel g _ (w479518 A ℓ U) _ hW]

theorem w126103 : w789039 := fun A g m φ U U' =>
  Finset.sum_congr rfl fun ℓ _ => by rw [w282637]

end w403962.w620020
