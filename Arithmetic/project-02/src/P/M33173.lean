import P.M86133

namespace w439130.w893729.v234420.w659673

open Filter Polynomial

variable {I : Type} (U : Ultrafilter I) (B : I → Type) [∀ i, Field (B i)]

def w341971 : Ideal (∀ i, B i) where
  carrier := {a | ∀ᶠ i in (U : Filter I), a i = 0}
  add_mem' {a b} ha hb := by filter_upwards [ha, hb] with i h1 h2; simp [h1, h2]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c a ha := by filter_upwards [ha] with i h; simp [h]

theorem w830391 (a : ∀ i, B i) : a ∈ w341971 U B ↔ ∀ᶠ i in (U : Filter I), a i = 0 :=
  Iff.rfl

theorem w775923 : (w341971 U B).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h => ?_, fun J x hIJ hx hxJ => ?_⟩
  · obtain ⟨i, hi⟩ := ((w830391 U B 1).mp h).exists
    exact one_ne_zero hi
  · have w713276 : ∀ᶠ i in (U : Filter I), x i ≠ 0 := Ultrafilter.eventually_not.mpr hx
    have hsub : 1 - x * (fun i => (x i)⁻¹) ∈ w341971 U B := by
      filter_upwards [w713276] with i hi
      simp [hi]
    simpa using J.add_mem (hIJ hsub) (J.mul_mem_right (fun i => (x i)⁻¹) hxJ)

instance : (w341971 U B).IsMaximal := w775923 U B

end w439130.w893729.v234420.w659673

namespace w439130.w893729.v234420

open Filter Polynomial w659673

theorem w675991 : w874261 := by
  intro I U B _
  let _ : Field ((∀ i, B i) ⧸ w341971 U B) := Ideal.Quotient.field _
  refine ⟨_ ⧸ w341971 U B, inferInstance, Ideal.Quotient.mk _, Ideal.Quotient.mk_surjective,
    fun a => Ideal.Quotient.eq_zero_iff_mem, fun h => ?_, fun h => ?_⟩
  · refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
    have hn : 0 < p.natDegree := Irreducible.natDegree_pos hirr
    choose c hc using fun j : Fin p.natDegree => Ideal.Quotient.mk_surjective (I := w341971 U B) (p.coeff j)
    have w432456 : ∀ i, ∃ r : B i,
        eval r (X ^ p.natDegree + ∑ j : Fin p.natDegree, C (c j i) * X ^ (j : ℕ)) = 0 := fun i =>
      IsAlgClosed.exists_root _ (by
        rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _), degree_X_pow]
        exact_mod_cast hn.ne')
    choose r hr using w432456
    have key : r ^ p.natDegree + ∑ j : Fin p.natDegree, c j * r ^ (j : ℕ) = 0 := by
      funext i
      have := hr i
      simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C] at this
      simpa [Finset.sum_apply] using this
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    have w000881 : eval (Ideal.Quotient.mk _ r) p =
        Ideal.Quotient.mk (w341971 U B) (r ^ p.natDegree + ∑ j : Fin p.natDegree, c j * r ^ (j : ℕ)) := by
      conv_lhs => rw [hp.as_sum]
      rw [Finset.sum_range]
      simp [eval_finsetSum, map_sum, hc]
    rw [w000881, key, map_zero]
  · refine charZero_of_inj_zero fun n hn => ?_
    rw [← map_natCast (Ideal.Quotient.mk (w341971 U B)), Ideal.Quotient.eq_zero_iff_mem, w830391] at hn
    obtain ⟨i, hi⟩ := hn.exists
    simpa using hi

end w439130.w893729.v234420
