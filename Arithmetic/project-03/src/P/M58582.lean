import P.M17601
import P.M44494

noncomputable section
namespace w439130.w611278.Dual
open MvPolynomial

namespace w146436

theorem w057492 {F : Type*} [Field F] (W : WeierstrassCurve.Projective F)
    (hΔ : W.Δ ≠ 0) {P : Fin 3 → F} (hP : P ≠ 0) (h : W.Equation P) : W.Nonsingular P := by
  by_cases hz : P 2 = 0
  · have hx : P 0 = 0 := by
      have h' := (WeierstrassCurve.Projective.equation_iff P).mp h
      simp only [hz, mul_zero, add_zero, zero_pow (two_ne_zero), pow_two] at h'
      exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by linear_combination -h')
    have hy : P 1 ≠ 0 := fun hy ↦ hP (funext fun i ↦ by fin_cases i <;> simp [hx, hy, hz])
    rw [WeierstrassCurve.Projective.nonsingular_of_Z_eq_zero hz]
    refine ⟨h, Or.inr ?_⟩
    simpa [hx] using hy
  · rw [WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hz]
    exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
      ((WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp h)

theorem w847849 {O : Type*} [CommRing O] (W : WeierstrassCurve.Projective O)
    (hΔ : IsUnit W.Δ) (k : Fin 3) (J : Ideal (MvPolynomial (Fin 3) O)) (hF : W.polynomial ∈ J)
    (hk : X k - 1 ∈ J) (hj : ∀ j, j ≠ k → pderiv j W.polynomial ∈ J) : J = ⊤ := by
  by_contra w513829
  obtain ⟨m, hm, w812727⟩ := Ideal.exists_le_maximal J w513829
  letI := Ideal.Quotient.field m
  set g := Ideal.Quotient.mk m
  set π : O →+* MvPolynomial (Fin 3) O ⧸ m := g.comp C
  set y : Fin 3 → MvPolynomial (Fin 3) O ⧸ m := fun i ↦ g (X i)
  have hg : ∀ p : MvPolynomial (Fin 3) O, eval y (p.map π) = g p := by
    intro p
    rw [eval_map]
    induction p using MvPolynomial.induction_on with
    | C a => simp [π]
    | add p q hp hq => simp [eval₂_add, hp, hq]
    | mul_X p i hp => simp [eval₂_mul, hp, y]
  have h0 : ∀ p ∈ J, g p = 0 := fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (w812727 hp)
  have hyk : y k = 1 := by
    have := h0 _ hk
    rwa [map_sub, map_one, sub_eq_zero] at this
  set W' := W.map π
  have w870431 : W'.Δ ≠ 0 := by
    have e : W'.Δ = π W.Δ := WeierstrassCurve.map_Δ _ _
    rw [e]
    exact (hΔ.map π).ne_zero
  have hE : eval y W'.polynomial = 0 := by
    rw [WeierstrassCurve.Projective.map_polynomial, hg]
    exact h0 _ hF
  have hj' : ∀ j, j ≠ k → eval y (pderiv j W'.polynomial) = 0 := fun j hjk ↦ by
    rw [WeierstrassCurve.Projective.map_polynomial, pderiv_map, hg]
    exact h0 _ (hj j hjk)
  have w058584 : eval y (pderiv k W'.polynomial) = 0 := by
    have hrel := W'.polynomial_relation y
    have hsum : ∑ i, y i * eval y (pderiv i W'.polynomial) = 0 := by
      rw [Fin.sum_univ_three]
      exact (hrel.symm.trans (by rw [hE, mul_zero]) : _)
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hj' j hjk, mul_zero]) (by simp), hyk,
      one_mul] at hsum
    exact hsum
  have w484628 : ∀ j, eval y (pderiv j W'.polynomial) = 0 := fun j ↦ by
    by_cases hjk : j = k
    · exact hjk ▸ w058584
    · exact hj' j hjk
  have hy0 : y ≠ 0 := fun h ↦ by
    have := congrFun h k
    rw [hyk] at this
    exact one_ne_zero this
  have hns := w057492 W' w870431 hy0 hE
  unfold WeierstrassCurve.Projective.Nonsingular at hns
  rcases hns.2 with h | h | h
  · exact h (w484628 0)
  · exact h (w484628 1)
  · exact h (w484628 2)

theorem w939535 {O : Type*} [CommRing O] (F : MvPolynomial (Fin 3) O)
    {j k : Fin 3} (hjk : j ≠ k) :
    pderiv j F ∈ w729997.w721116 O (Ideal.span {F, X k - 1}) := by
  set I : Ideal (MvPolynomial (Fin 3) O) := Ideal.span {F, X k - 1}
  have hFI : F ∈ I := Ideal.subset_span (by simp)
  have w669937 : X k - 1 ∈ I := Ideal.subset_span (by simp)
  set u : I.Cotangent := I.toCotangent ⟨F, hFI⟩
  set v : I.Cotangent := I.toCotangent ⟨X k - 1, w669937⟩
  let δ : Derivation O (MvPolynomial (Fin 3) O) I.Cotangent :=
    (LinearMap.toSpanSingleton _ _ (u - pderiv k F • v)).compDer (pderiv j) +
      (LinearMap.toSpanSingleton _ _ (pderiv j F • v)).compDer (pderiv k)
  have hδ : ∀ p, δ p = pderiv j p • (u - pderiv k F • v) + pderiv k p • (pderiv j F • v) := by
    intro p
    simp [δ, Derivation.coe_comp, LinearMap.toSpanSingleton_apply]
  have w789391 : δ F = pderiv j F • u := by
    rw [hδ, smul_sub, smul_smul, smul_smul, mul_comm (pderiv k F)]
    abel
  have w037486 : δ (X k - 1) = pderiv j F • v := by
    rw [hδ]
    simp [pderiv_X, Pi.single_apply, hjk]
  refine ⟨δ, fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hf
  have e : I.toCotangent ⟨a * F + b * (X k - 1), hf⟩ = a • u + b • v := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg _ (Subtype.ext (by simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]))
  change δ (a * F + b * (X k - 1)) = _
  rw [e, map_add, Derivation.leibniz, Derivation.leibniz, w789391, w037486,
    Ideal.Cotangent.smul_eq_zero_of_mem hFI, Ideal.Cotangent.smul_eq_zero_of_mem w669937]
  simp only [add_zero, smul_add, smul_smul, mul_comm a, mul_comm b]

end w146436

open w146436 in
theorem w661528 : w146436 := by
  intro O B _ _ _ W k φ hΔ hφ w441061
  let : Algebra (MvPolynomial (Fin 3) O) B := φ.toRingHom.toAlgebra
  have : IsScalarTower O (MvPolynomial (Fin 3) O) B :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  have w759481 : RingHom.ker (algebraMap (MvPolynomial (Fin 3) O) B) =
      Ideal.span {W.polynomial, X k - 1} := w441061
  have hfp : Algebra.FinitePresentation O B :=
    Algebra.FinitePresentation.of_surjective (f := φ) hφ (by
      change (RingHom.ker (algebraMap (MvPolynomial (Fin 3) O) B)).FG
      rw [w759481]
      exact Submodule.fg_span (Set.toFinite _))
  have h1 : (1 : MvPolynomial (Fin 3) O) ∈
      w729997.w721116 O (RingHom.ker (algebraMap (MvPolynomial (Fin 3) O) B)) := by
    rw [w759481, w847849 W hΔ k _
      (w729997.w767864 (P := O) _ (Ideal.subset_span (by simp)))
      (w729997.w767864 (P := O) _ (Ideal.subset_span (by simp)))
      (fun j hj ↦ w939535 _ hj)]
    exact Submodule.mem_top
  exact ⟨w729997.w961834 hφ h1, hfp⟩

end w439130.w611278.Dual
