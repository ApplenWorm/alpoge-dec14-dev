import P.M20782
import P.M86415

set_option autoImplicit false
open MvPolynomial
namespace w675311
open w529457 in
theorem w557616 : w729692 := by
  intro s N d A _ G h
  have t : ∀ β, w553143 d (w258717 G) β = _ := fun β => w504903 G β.1
  refine ⟨fun γ m => ?_, v365672 G, fun β => ?_, fun γ r => ?_, fun α => ⟨v482476 α, (v811181 G _).trans (congrArg Matrix.det (Matrix.ext fun j l => ?_))⟩, v957874 G, fun _ _ => v182749 G, ac G,
    fun _ _ _ D => w685942 G D⟩
  · have e := v957260 G h (((v811181 G γ).symm.trans_ne (mem_support_iff.1 m)))
    refine Finset.mem_filter.2 ⟨Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩, e⟩
    rw [Fintype.sum_prod_type]
    simp [e]
  · rw [t]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [show (w258717 G).coeff γ = _ from v811181 G γ]
    by_cases z : (v888293 G γ).det = 0
    · rw [z, zero_smul]
      exact zero_mem _
    · rw [v179057]
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨v482476 fun i => γ.curry (l.succAbove i),
        Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩⟩, t _⟩)
      have e : ∀ i, ∑ x, (v482476 fun i => γ.curry (l.succAbove i)) (i, x) = d := fun i =>
        (Finset.sum_congr rfl fun x _ => DFunLike.congr_fun (w507437 (fun i => γ.curry (l.succAbove i)) i) x).trans (v957260 G h z _)
      rw [Fintype.sum_prod_type]
      simp [e]
  · rw [v888293, Matrix.of_apply, w507437, Matrix.of_apply]
end w675311
