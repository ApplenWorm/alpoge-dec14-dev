import P.M26994
import P.M85140
import P.M40265

namespace w439130.w902588.w880667

open Module v581810
open scoped Classical NNReal

theorem w689527 : w196453 := by
  intro cl k F _ _ _ _ E Z γ c hγ hd
  have reg : ∀ P ∈ Z, ∀ q : w169090 k E, P.v494659 0 (q.1 * γ P) := fun P h q => by
    simpa using P.w058150 cl.w633397 ((cl.w335429 _ _ _ _).1 q.2 P) (Or.inr (hγ P h).2.ge)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : w169090 k E →ₗ[k] Z → k, ∀ q P, Φ q P = P.1.val (q * γ P) := ⟨
    { toFun := fun q P => P.1.val (q * γ P)
      map_add' := fun q q' => funext fun P => by
        simpa [add_mul] using P.1.v854966 cl.w633397 cl.w252861 cl.w041664 cl.w701526 (reg P P.2 q) (reg P P.2 q')
      map_smul' := fun a q => funext fun P => by simpa using P.1.v210575 cl a (reg P P.2 q) }, fun _ _ => rfl⟩
  have dg : v211053.v957260 (E - ∑ x ∈ Z, Finsupp.single x 1) = E.v957260 - Z.card := by
    rw [v211053.w670036, v211053.v957260.eq_1 (∑ x ∈ Z, _), Finsupp.sum_finsetSum_index (by simp) (by simp) |>.symm]
    simp
  have := cl.w581873 k F E
  have := cl.w581873 k F (E - ∑ x ∈ Z, Finsupp.single x 1)
  have e1 := Φ.finrank_range_add_finrank_ker
  have e2 := Submodule.finrank_mono (show (LinearMap.ker Φ).map (w169090 k E).subtype ≤
      w169090 k (E - ∑ x ∈ Z, Finsupp.single x 1) by
    rintro _ ⟨q, hq, rfl⟩
    refine (cl.w335429 _ _ _ _).2 fun P => ?_
    rw [Finsupp.sub_apply, w002687]
    split_ifs with h
    · refine (eq_or_ne q.1 0).imp_right fun q0 => ?_
      have := (P.v089108 cl (reg P h q)).1 ((hΦ q ⟨P, h⟩).symm.trans (congrFun (LinearMap.mem_ker.1 hq) _))
      rw [P.w428718 (mul_ne_zero q0 (hγ P h).1), cl.w633397 k F P _ _ q0 (hγ P h).1, (hγ P h).2] at this
      change _ ≤ P.v121985 q.1
      omega
    · simpa using (cl.w335429 _ _ _ _).1 q.2 P)
  rw [Submodule.finrank_map_subtype_eq] at e2
  have w694113 := cl.w556807 k F E (by omega)
  have w033666 := cl.w556807 k F (E - ∑ x ∈ Z, Finsupp.single x 1) (by omega)
  have w574061 := (LinearMap.range Φ).finrank_le
  obtain ⟨q, hq⟩ := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range Φ) (by
    rw [finrank_pi, Fintype.card_coe] at w574061 ⊢
    omega)) fun P => c P
  exact ⟨q, q.2, fun P h => (hΦ q ⟨P, h⟩).symm.trans (congrFun hq _)⟩

end w439130.w902588.w880667
