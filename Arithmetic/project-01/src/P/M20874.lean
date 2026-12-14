module
public import P.M83000

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w666779

open MvPolynomial Matrix

public theorem w516077 : v730844 := by
  intro K ι _ _ d m z hz
  classical
  let Q : MvPolynomial (Fin d) K := ∏ j, ∑ j', X j' * C (eval (z j) (m j'))
  have hQ : Q ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ h => hz j ?_
    have := congrArg (eval (Pi.single j 1)) h
    simpa [Pi.single_apply] using this
  obtain ⟨c, hc⟩ : ∃ c, eval c Q ≠ 0 := by
    by_contra h
    push_neg at h
    exact hQ (MvPolynomial.funext fun x => by simpa using h x)
  refine ⟨c, fun j => ?_⟩
  have hc' : ∏ j, ∑ j', c j' * eval (z j) (m j') ≠ 0 := by simpa [Q] using hc
  have := Finset.prod_ne_zero_iff.mp hc' j (Finset.mem_univ _)
  simpa [map_sum] using this

public theorem w080888 : w729584 := by
  intro K L _ r v w573381
  classical
  let w : L → Fin r → K := fun l i => v i l
  have w477261 : Submodule.span K (Set.range w) = ⊤ := by
    by_contra w713276
    obtain ⟨f, w029106, w441061⟩ :=
      (Submodule.span K (Set.range w)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr w713276)
    apply w029106
    have hc : ∀ i, f (fun j => if i = j then 1 else 0) = 0 := by
      have hsum : ∑ i, f (fun j => if i = j then 1 else 0) • v i = 0 := by
        funext l
        have hl : f (w l) = 0 := w441061 (Submodule.subset_span ⟨l, rfl⟩)
        rw [LinearMap.pi_apply_eq_sum_univ] at hl
        simpa [w, Finset.sum_apply, mul_comm] using hl
      exact Fintype.linearIndependent_iff.mp w573381 _ hsum
    exact LinearMap.ext fun x => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [hc]
  obtain ⟨s, w221939, hss, hsi⟩ := exists_linearIndependent K (Set.range w)
  rw [w477261] at hss
  let b : Module.Basis s K (Fin r → K) := .mk hsi (by rw [Subtype.range_coe, hss])
  haveI : Fintype s := FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card s = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ i, ∃ l, w l = ((e i : s) : Fin r → K) := fun i => w221939 (e i).2
  choose col hcol using hmem
  refine ⟨col, ?_⟩
  have hli : LinearIndependent K (Matrix.of fun i i' => v i (col i')).col := by
    have : (Matrix.of fun i i' => v i (col i')).col = fun i' => ((e i' : s) : Fin r → K) := by
      funext i'
      rw [← hcol i']
      rfl
    rw [this]
    exact hsi.comp _ e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp hli)).ne_zero

end w439130.w611278.w960669.w666779
