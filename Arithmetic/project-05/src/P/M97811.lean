module
public import P.M41487

@[expose] public section

noncomputable section

namespace w387988.w206840

open Polynomial w351061 w439130.V.w618655

private theorem w636011 {G : ℕ → ℕ} (h : w767388 G) (g : ℕ) :
    2 ^ g * (2 * (g + 1) * g + 2) ≤ G^[5] g := by
  have h₁ : g + 2 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact h.w188650 g
  have ha : 2 * (g + 1) ≤ G^[2] g := h.v904578 (by omega) (by omega)
  have hb : 2 * (g + 1) * g ≤ G^[3] g := h.v904578 ha (h.up (h.w016201 1 g) (by norm_num))
  have hc : 2 * (g + 1) * g + 2 ≤ G^[4] g :=
    h.v707039 hb (h.up (show 2 ≤ G^[1] g by omega) (by norm_num))
  exact h.v904578 (h.up (h.w089393 (h.w016201 1 g)) (by norm_num)) hc

theorem w899110 : w328014 := by
  intro G G' hG w432456 w728137 g F _ _ P Q hP hPb hQ hQP
  have w795580 : Q.natDegree ≤ g := (natDegree_le_of_dvd hQP hP).trans hPb.1
  refine ⟨w795580.trans (hG.le (i := 0) le_rfl (by norm_num)), fun k ↦ ?_⟩
  let L := Q.SplittingField
  have : NumberField L := NumberField.of_module_finite F L
  have hsplit := SplittingField.splits Q
  have w295639 : (Q.map (algebraMap F L)).Monic := hQ.map _
  have hroots : ∀ r ∈ (Q.map (algebraMap F L)).roots, ht r ≤ 2 * ((g : ℝ) + 1) * g + 1 := by
    intro r hr
    have w669174 : aeval r Q = 0 := by
      rw [mem_roots w295639.ne_zero, IsRoot.def] at hr
      rwa [aeval_def, eval₂_eq_eval_map]
    have w895930 : aeval r P = 0 := by
      obtain ⟨c, rfl⟩ := hQP
      simp [w669174]
    exact w432456 F L P g g r hP hPb.1 hPb.2 w895930
  have hcoeff := w728137 L _ _ (by positivity) hroots k
  rw [← hsplit.eq_prod_roots_of_monic w295639, coeff_map, w428660] at hcoeff
  have hcard : (Q.map (algebraMap F L)).roots.card ≤ g := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_map]
    exact w795580
  have w083233 : 2 ^ g * (2 * (g + 1) * g + 2) ≤ G' g :=
    hG.le (w636011 hG.1 g) (by norm_num)
  calc ht (Q.coeff k)
      ≤ 2 ^ (Q.map (algebraMap F L)).roots.card * (2 * ((g : ℝ) + 1) * g + 1 + 1) := hcoeff
    _ ≤ 2 ^ g * (2 * ((g : ℝ) + 1) * g + 2) := by
      rw [add_assoc, one_add_one_eq_two]
      gcongr
      norm_num
    _ ≤ G' g := by exact_mod_cast w083233

end w387988.w206840
