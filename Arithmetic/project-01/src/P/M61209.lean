import Mathlib
import P.M18978
import P.M11879
import P.M27417
import P.M87864

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G.w295766

noncomputable section

theorem w469217 (l : ℂ) :
    (w733392.w651222 l).c₄ = 16 * (l ^ 2 - l + 1) ∧ (w733392.w651222 l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  constructor
  · simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, w733392.w651222, w733392.v150566]
    ring
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, w733392.w651222, w733392.v150566]
    ring

open Polynomial in
theorem w136379 : w099071.G.w843619 := by
  intro F hF x hx
  set w943003 : F := ⟨x, hx⟩ with hxF
  set P : F[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C w943003 * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hP
  set Q : ℂ[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C x * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hQ
  have hPQ : P.map (algebraMap F ℂ) = Q := by
    simp [hP, hQ, hxF]
    left
    rfl
  have w795580 : Q.natDegree = 6 := by rw [hQ]; compute_degree!
  have w307765 : Q ≠ 0 := by
    intro h; rw [h] at w795580; simp at w795580
  have w308868 : Q.degree ≠ 0 := by
    rw [degree_eq_natDegree w307765, w795580]; decide
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root Q w308868
  have hl' : 256 * (l ^ 2 - l + 1) ^ 3 - x * (l ^ 4 - 2 * l ^ 3 + l ^ 2) = 0 := by
    simpa [hQ, IsRoot] using hl
  have w308160 : l ≠ 0 := by
    rintro rfl; norm_num at hl'
  have w239942 : l ≠ 1 := by
    rintro rfl; norm_num at hl'
  have hP0 : P ≠ 0 := by
    intro h; apply w307765; rw [← hPQ, h, Polynomial.map_zero]
  have w372025 : aeval l P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hPQ]; exact hl
  have hint : IsIntegral F l := (IsAlgebraic.isIntegral ⟨P, hP0, w372025⟩)
  have hPdeg : P.natDegree ≤ 6 := by rw [hP]; compute_degree
  have hfr : Module.finrank F (IntermediateField.adjoin F {l}) ≤ 6 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F l hP0 w372025)).trans hPdeg
  have w617967 : 0 < Module.finrank F (IntermediateField.adjoin F {l}) := by
    have : FiniteDimensional F (IntermediateField.adjoin F {l}) :=
      IntermediateField.adjoin.finiteDimensional hint
    exact Module.finrank_pos
  have hF0 : 0 < Module.finrank ℚ F := Module.finrank_pos
  have w102971 : Module.finrank ℚ ((IntermediateField.adjoin F {l}).restrictScalars ℚ) =
      Module.finrank ℚ F * Module.finrank F (IntermediateField.adjoin F {l}) := by
    rw [Module.finrank_mul_finrank ℚ F (IntermediateField.adjoin F {l})]
    rfl
  refine ⟨l, w308160, w239942, ?_, (IntermediateField.adjoin F {l}).restrictScalars ℚ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h4, hD⟩ := w469217 l
    rw [h4, hD]
    have w713276 : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
      have : l - 1 ≠ 0 := sub_ne_zero.2 w239942
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ w308160)) (pow_ne_zero _ this)
    rw [div_eq_iff w713276]
    linear_combination 16 * hl'
  · intro y hy
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F {l}) (⟨y, hy⟩ : F)
  · rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.mem_adjoin_simple_self F l
  · exact Module.finite_of_finrank_pos (by rw [w102971]; positivity)
  · rw [w102971, mul_comm]
    exact Nat.mul_le_mul_right _ hfr


theorem w038945 {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (w733392.w651222 l).map φ = w733392.w651222 (φ l) := by
  simp only [w733392.w651222, w733392.v150566, WeierstrassCurve.map, map_zero, map_neg, map_add, map_one]

theorem w898592 {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (w733392.w651222 (φ l)).c₄ ^ 3 / (w733392.w651222 (φ l)).Δ = φ ((w733392.w651222 l).c₄ ^ 3 / (w733392.w651222 l).Δ) := by
  rw [← w038945, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem w481782 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (l' : AlgebraicClosure K) (w068746 : w733392.w556726.w825720 W l') :
    (w733392.w651222 l').c₄ ^ 3 / (w733392.w651222 l').Δ =
      algebraMap K (AlgebraicClosure K) (W.c₄ ^ 3 / W.Δ) := by
  obtain ⟨w775528, w553929⟩ := w068746
  have hu : (↑w775528.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  rw [← w553929, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀,
    map_pow]
  rcases eq_or_ne (algebraMap K (AlgebraicClosure K) W.Δ) 0 with h | h
  · rw [h]; simp
  · field_simp

theorem w524007 (w320672 : w099071.G.w847895) : w099071.G.w517629 := by
  intro F hF l w641499 l' w068746 ι L w117693 β hβ
  by_contra w713276
  have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
    rintro ⟨n, rfl⟩; exact w713276 ⟨n, rfl⟩
  have w672386 : w099071.w974330 (w099071.P.w289135 L) := (w099071.J.w346536 _).2 ⟨L, rfl, β, hβ', hβ⟩
  have hj : w099071.P.w289135 L = (ι.comp (algebraMap F (AlgebraicClosure F)))
      ((w733392.w651222 l).c₄ ^ 3 / (w733392.w651222 l).Δ) := by
    rw [w099071.J.w714718.2.1 L (ι l') w117693, w898592, w481782 _ l' w068746]
    rfl
  have hx : ((w733392.w651222 (l : ℂ)).c₄ ^ 3 / (w733392.w651222 (l : ℂ)).Δ) =
      algebraMap F ℂ ((w733392.w651222 l).c₄ ^ 3 / (w733392.w651222 l).Δ) := w898592 (algebraMap F ℂ) l
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  obtain ⟨σ, hσ⟩ := w099071.C.w383958 ℚ F ((ι.comp (algebraMap F (AlgebraicClosure F))).toRatAlgHom)
    (IsScalarTower.toAlgHom ℚ F ℂ)
  have w507174 : σ (w099071.P.w289135 L) = (w733392.w651222 (l : ℂ)).c₄ ^ 3 / (w733392.w651222 (l : ℂ)).Δ := by
    rw [hj, hx]
    exact congrArg (fun φ : F →ₐ[ℚ] ℂ => φ ((w733392.w651222 l).c₄ ^ 3 / (w733392.w651222 l).Δ)) hσ
  obtain ⟨N, hN2, hN⟩ := (w099071.J.w128835 _).1 w672386
  have h2 := w320672 σ.toRingHom N _ _ hN
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h2
  rw [w507174] at h2
  exact w641499 ((w099071.J.w128835 _).2 ⟨N, hN2, h2⟩)

end

end w099071.G.w295766

namespace w099071.G

theorem w300893 : w843619 := w295766.w136379

theorem w121780 (h : w847895) : w517629 := w295766.w524007 h

end w099071.G
