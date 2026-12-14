import P.M62711
import P.M59301
import P.M75655
import P.M99448
import P.M22613
set_option autoImplicit false
open MvPolynomial w439130.v734797 in
theorem w249175.P.w626225 (w661475 : w249175.w573538) : w249175.w392073 := by
  intro ι _ R S hι hS hz
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial ι w249175.Q) S).1 (IsNoetherian.noetherian _)
  choose h d e using fun i => w999472 w099570 w742928 w249175.Q ι (Option s) (R + 1) (fun o => o.elim (X i - 1) Subtype.val) (by
      rintro (_ | P)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (totalDegree_one.trans_le (by omega)))
      · obtain ⟨e, l, p⟩ := hS _ (s1 P.2)
        exact p.totalDegree_le.trans (by omega)) fun y => by_contra fun z => by
      obtain ⟨x, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := w249175.Q) (K := AlgebraicClosure w249175.Q)).2.comp_left y
      simp only [aeval_algebraMap_apply, map_ne_zero, not_exists, not_not] at z
      have := z none
      rw [hz x fun P a => (Submodule.span_le (p := RingHom.ker (eval x))).2 (fun Q c => z (some ⟨Q, c⟩)) (s2.le (Submodule.subset_span a))] at this
      simp at this
  refine ⟨_, (w249175.P.w231060.v952775 hι (show R + 5 ≤ R + 65536 by omega)).trans (w661475.2.2.1 0 R _ (w661475.2.1 0 R)),
    w249175.P.w231060.all fun i => w249175.P.w231060.w857491 (fun P m => (hS P m).imp fun _ q => q.2) (d i none) ?_⟩
  have := e i
  rw [Fintype.sum_option] at this
  exact (sub_eq_of_eq_add' this.symm).symm.subst (motive := (· ∈ Ideal.span S)) (Ideal.sum_mem _ fun P _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (s1 P.2)))
