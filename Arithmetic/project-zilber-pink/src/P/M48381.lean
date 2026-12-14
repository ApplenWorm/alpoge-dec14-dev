module

public import P.M38654

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace w357961
universe u

theorem w710691 {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
    {ι κ J : Type} [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W)
    (j : J) :
    (fun k => v089970 W (Matrix.blockDiagonal t) x (k, j)) = v089970 W (t j) fun i => x (i, j) := by
  funext k; simp [w830422, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]

namespace v747052.Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem w029927 [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (v361912 A).map (Matrix.blockDiagonal t) = v361912 fun j => (A j).map (t j) := by
  refine Sub.ext fun x => ⟨fun hx => ?_, fun h => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := v501117.1 hx
    exact v089462.2 fun j => v501117.2 ⟨_, v089462.1 hy j, (w710691 t y j).symm⟩
  choose y hy e using v089462.1 h
  exact v501117.2 ⟨fun p => y p.2 p.1, v089462.2 hy,
    funext fun p => (congrFun (w710691 t _ p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem w953800 [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (v361912 B).v663963 (Matrix.blockDiagonal t) = v361912 fun j => (B j).v663963 (t j) :=
  Sub.ext fun x => by simp only [v205885, v089462, w710691]

omit [Fintype κ] in
theorem w893910 {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1)
    (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => v089970 M.W t x k) ∈ V.1 := by
  convert V.1.sum_mem (t := Finset.univ) fun i _ => h i (v501117.2 ⟨_, hx i, rfl⟩) using 1
  funext; simp [w830422, Finset.sum_apply]

end v747052.Sub

namespace w924590
variable {R : Type} [CommRing R] (M : w924590.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open v747052 v747052.Sub

theorem w957219 (U : M.tov747052.Sub Unit) (V : J → M.tov747052.Sub Unit) {X : M.tov747052.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) :
    ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  classical
  let C (j : J) := (V j).v663963 (w996693 R fun _ : Unit => j)
  let Y (s : Finset J) := U.pow J ⊓ s.inf C
  have key (s : Finset J) : ∑ j ∈ s, M.rel U (V j) ≤ M.rel (U.pow J) (Y s) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hU : U ≤ (Y s).map (w996693 R fun _ => a) := Sub.v186788.2 fun u hu => v501117.2
        ⟨Pi.single a (u ()), by
          simp only [Y, v105341, w257107, Finset.inf_eq_iInf, Submodule.mem_inf,
            Submodule.mem_iInf]
          refine ⟨v998217.2 fun i => ?_, fun j hj => w336600.2 ?_⟩ <;>
            simp only [Pi.single_apply, Function.comp_def] <;> split_ifs with e
          exacts [hu, U.1.zero_mem, absurd (e ▸ hj) ha, (V j).1.zero_mem], by ext; simp⟩
      rw [Finset.sum_insert ha,
        show Y (insert a s) = Y s ⊓ C a by simp only [Y, Finset.inf_insert]; ac_rfl,
        M.rel_add inf_le_left inf_le_left, M.w961613 (Y s), add_comm]
      exact add_le_add ih ((M.w473026 hU _).trans_eq (M.v817723 _ _ _))
  exact (key _).trans <| (M.w895721 _ <| le_inf inf_le_left <| Finset.le_inf fun j _ =>
    inf_le_right.trans <| Sub.v186788.2 fun x hx => w336600.2 (h x hx j)).trans_eq
    (M.w961613 _ _)

end w924590

end w357961
