module
public import P.M28047

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w740849
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

private theorem w521773 (p : ℕ) [Fact p.Prime] {κ : Type} {n : ℕ} (hn : 0 < n) (v : v973332 fun _ : κ => n)
    (w573381 : v.1.2 = 0) : v957260 p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [v957260, Finsupp.weight_single]
  simp only [w269440, w573381, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
  push_cast
  field_simp

theorem w151802 : w668553 := by
  intro p _ K _ _ n k ι κ r q hn hk
  classical
  let v : v973332 fun _ : κ => n := ⟨(q, 0), hn⟩
  have w795580 := w521773 p hn v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), ?_, ?_⟩
  · rw [X_pow_eq_monomial]
    refine ⟨?_, ?_⟩
    · rw [w360719, SetLike.mem_coe, mem_restrictSupport_iff]
      simp [support_monomial, w795580]
    · rw [w271546, SetLike.mem_coe, mem_restrictSupport_iff]
      simp only [support_monomial, one_ne_zero, ite_false, Finset.coe_singleton, Set.singleton_subset_iff,
        Set.mem_ofPred_eq, w795580]
      exact_mod_cast hk
  · rw [AlgHom.toLinearMap_apply, map_pow, ev, aeval_X]

end w439130.v262029.w487073.w740849
