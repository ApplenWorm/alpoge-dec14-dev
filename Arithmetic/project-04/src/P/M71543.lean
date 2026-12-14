import P.M87777
import P.M21712
import P.M78307

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w903466

theorem w515422 {T : v556251} {Γ : Type} [Group Γ] (a : T.w696799 Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.w247121 φ (a.app g S) = a.app g (T.w247121 φ S) := by
  unfold v556251.w247121
  rw [a.sup g _ hS _ (T.w647272 _ _ v556251.w909028), a.w103770]

theorem w896765 (A : v746865) (ℓ : Nat.Primes) (g : w354531 v642603) (φ : ℝ) (U U' : A.M.Sub Unit) :
    w927660.w903618 ℓ φ (w362792 A g U) (w362792 A g U') = w927660.w903618 ℓ φ U U' := by
  have hU : A.w199037 ℓ U ∈ (A.pl ℓ).T.C Unit := (A.w087250 ℓ U).1.1
  have hU' : A.w199037 ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.w087250 ℓ U').1.1
  have hW : (A.pl ℓ).T.w247121 φ (A.w199037 ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold v556251.w247121
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.w647272 _ _ v556251.w909028)
  unfold w927660.w903618 w362792
  rw [← A.w378212 ℓ g Unit U, ← A.w378212 ℓ g Unit U', w515422 (A.w167406 ℓ) g φ hU',
    (A.w167406 ℓ).rel g _ hU _ hW]

theorem w208180 : w682172 := by
  intro A g m φ U U'
  unfold w175802.w862484
  exact Finset.sum_congr rfl fun ℓ _ => by rw [w896765]

end w439130.E.v307400
