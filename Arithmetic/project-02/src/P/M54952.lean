import P.M97857

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

open NumberField in
theorem w862626 : w284510 := by
  intro w085426 hp E _ _ _ T
  have add (y y') (h : v869863 T y) (h' : v869863 T y') :
      v869863 T (fun v => y v + y' v) ∧ T.v333875 (fun v => y v + y' v) = T.v333875 y + T.v333875 y' := by
    refine ⟨(h.union h').subset (Function.support_add _ _), ?_⟩
    simp only [Ext.v333875, mul_add, Finset.sum_add_distrib]
    rw [finsum_add_distrib h h']
    ring
  have zero : v869863 T (fun _ => 0) ∧ T.v333875 (fun _ => 0) = 0 := by simp [v869863, Ext.v333875]
  refine ⟨fun v => ?_, fun y y' h h' => ⟨(add y y' h h').1, (add y y' h h').2, fun c h1 h2 => ?_⟩,
    fun y c h => ⟨h.subset fun v w573381 => right_ne_zero_of_mul w573381, ?_⟩, fun ι _ y h => ?_, fun a ha => ?_⟩
  · have hna : IsNonarchimedean (fun x : E => v x) := fun a b => FinitePlace.add_le v a b
    obtain ⟨β, hβ⟩ := w085426 w687479 (T.fin v) fun n => by
      rw [← map_natCast (algebraMap E w687479), T.w427449]
      exact hna.apply_natCast_le_one (by simp) (map_one v)
    rw [hβ]
    exact w251884 β
  · have h3 : ∑ᶠ v, y (T.fin v) ≤ ∑ᶠ v, y' (T.fin v) := finsum_le_finsum' h h' h2
    have h4 : ∑ v : InfinitePlace E, v.mult * y (T.inf v) ≤ ∑ v : InfinitePlace E, v.mult * (y' (T.inf v) + c) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h1 v) (Nat.cast_nonneg _)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at h4
    simp only [Ext.v333875]
    linarith
  · simp only [Ext.v333875, mul_add, Finset.mul_sum, mul_finsum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  · induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simpa using zero
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ⟨(add _ _ (h i) ih.1).1, by rw [(add _ _ (h i) ih.1).2, ih.2]⟩
  · obtain ⟨c, rfl⟩ := ha
    by_cases hc : c = 0
    · simpa [hc] using zero
    have h1 := (hp.sum E T Unit (fun _ => up c) fun _ => ⟨c, rfl⟩).1 fun h => hc (by simpa using congrFun h ())
    have h2 := hp.rel E Unit fun _ => c
    rw [← h2, Height.logHeight_eq_zero_of_subsingleton] at h1
    simpa [v869863] using h1

end w439130.w893729.v999155
