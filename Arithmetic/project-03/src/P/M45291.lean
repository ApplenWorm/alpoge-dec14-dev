module
public import P.M53790

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 Fintype
open scoped Nat

variable {g M : ℕ}
theorem w633502 {G : ℕ → ℕ} (hC : v251379 G) (E : w198150) (ψ : w951984 g →+* E.K) {s : ℕ}
    (hw : E.w889322 s fun o => ψ (w874278 g M o)) :
    ∃ z : Fin (G s) → w951984 g, E.w889322 (G s) (fun i => ψ (z i)) ∧
      (∀ i, z i ∈ w868461 g M ∧ IsIntegral (w181654 g M) (z i)) ∧
      ∀ x ∈ w868461 g M, IsIntegral (w181654 g M) x →
        x ∈ Submodule.span (w181654 g M) (Set.range z) := by
  classical
  set w := fun o => ψ (w874278 g M o)
  obtain ⟨z', w977455, hz', w477261⟩ := hC E s _ w hw
  set w023991 : w951984 g →ₐ[ℚ] E.K := ψ.toRatAlgHom
  have hinj : Function.Injective ψ := ψ.injective
  have hgen : ∀ y ∈ gen w, ∃ x ∈ w868461 g M, ψ x = y := by
    intro y hy
    have hle : (gen w).toSubfield ≤ (w868461 g M).map ψ := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, rfl⟩
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem _ q
      · rintro _ ⟨o, rfl⟩
        exact Subfield.mem_map.2 ⟨w874278 g M o, Subfield.subset_closure ⟨o, rfl⟩, rfl⟩
    exact Subfield.mem_map.1 (hle hy)
  have w390758 : ∀ r ∈ w181654 g M, ψ r ∈ w978860 w := by
    have hle : w181654 g M ≤ (w978860 w).comap w023991 := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Algebra.subset_adjoin ⟨o, rfl⟩)
    exact fun r hr => hle hr
  have w905798 : ∀ t ∈ w978860 w, ∃ r ∈ w181654 g M, ψ r = t := by
    have hle : w978860 w ≤ (w181654 g M).map w023991 := Algebra.adjoin_le (by
      rintro _ ⟨o, rfl⟩
      exact Subalgebra.mem_map.2 ⟨w874278 g M o, Algebra.subset_adjoin ⟨o, rfl⟩, rfl⟩)
    exact fun t ht => Subalgebra.mem_map.1 (hle ht)
  let f : w181654 g M →ₐ[ℚ] w978860 w :=
    (w023991.comp (w181654 g M).val).codRestrict _ fun r => w390758 r r.2
  have hf : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨r, hr, rfl⟩ := w905798 t ht
    exact ⟨⟨r, hr⟩, rfl⟩
  have hcomm : (algebraMap (w978860 w) E.K).comp f.toRingHom =
      ψ.comp (algebraMap (w181654 g M) (w951984 g)) := RingHom.ext fun _ => rfl
  have w266882 : ∀ x, IsIntegral (w978860 w) (ψ x) → IsIntegral (w181654 g M) x := by
    rintro x ⟨p, w527694, hp⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
      ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective f.toRingHom hf p)) w527694
    refine ⟨q, hqm, hinj ?_⟩
    rw [Polynomial.hom_eval₂, ← hcomm, ← Polynomial.eval₂_map, hq, hp, map_zero]
  choose z w191572 w095202 using fun i => hgen (z' i) (hz' i).1
  obtain rfl : z' = fun i => ψ (z i) := funext fun i => (w095202 i).symm
  refine ⟨z, w977455, fun i => ⟨w191572 i, w266882 _ (hz' i).2⟩, fun x hx hxi => ?_⟩
  have hmem : ψ x ∈ gen w := by
    have hle : w868461 g M ≤ (gen w).toSubfield.comap ψ := Subfield.closure_le.2 (by
      rintro _ ⟨o, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩)
    exact hle hx
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (w477261 _ hmem (IsIntegral.map_of_comp_eq f.toRingHom ψ hcomm hxi))
  choose r hr using fun i => hf (c i)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨r, hinj ?_⟩
  rw [← hc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hr i]
  rfl

end w439130.w611278.w808686
