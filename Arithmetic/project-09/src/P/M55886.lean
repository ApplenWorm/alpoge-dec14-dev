module
public import P.M23429
public import P.M71689

@[expose] public section

noncomputable section
namespace w439130.w056610.w752253
open w351061

private theorem w268920 {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (d : ι → Derivation ℚ K K) (y : K) : (∑ a ∈ s, c a • d a) y = ∑ a ∈ s, c a * d a y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, Derivation.smul_apply, ih,
      smul_eq_mul]

theorem w957623 (P : Pair) (b : Fin (P.M + 1)) :
    ∃ σ : Fin P.n → Fin (P.M + 1), (Matrix.of fun i j => P.w107538 j (P.x (σ i) / P.x b)).det ≠ 0 := by
  refine w049443 (fun l j => P.w107538 j (P.x l / P.x b)) fun c hc => ?_
  have hE : ∑ j, c j • P.w107538 j = 0 := by
    refine w594846 P b _ fun l => ?_
    rw [w268920 (K := P.K)]
    simpa only [mul_comm (c _)] using hc l
  funext j
  exact Fintype.linearIndependent_iff.mp P.w107538.linearIndependent c hE j

end w439130.w056610.w752253
