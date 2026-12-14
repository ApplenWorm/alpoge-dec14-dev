import Mathlib
import P.M61274

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.C

noncomputable section

namespace w238573

open Polynomial IntermediateField

def w280127 {r : ℕ} (Ψ : Polynomial (Polynomial w340002)) : MvPolynomial (Fin r ⊕ Fin 2) w340002 :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
    (MvPolynomial.X (Sum.inr 1)) Ψ

theorem w470427 {r : ℕ} (v : Fin r ⊕ Fin 2 → ℂ) (Ψ : Polynomial (Polynomial w340002)) :
    MvPolynomial.aeval v (w280127 Ψ) = evalEval (v (Sum.inr 0)) (v (Sum.inr 1)) (w211169 w340002 Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
        (MvPolynomial.X (Sum.inr 1)))) =
      (Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (w211169 w340002) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
            (MvPolynomial.X (Sum.inr 1)))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (w211169 w340002)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [w211169]
        · simp [w211169]
      exact RingHom.congr_fun h2 q
    · simp [w211169]
  have := RingHom.congr_fun key Ψ
  simpa [w280127, Polynomial.coe_evalEvalRingHom] using this

theorem w165945 (w736210 : w400965) (w320672 : w099071.G.w847895) (w513829 : w099071.J.w935334) (c' x : ℂ) (hc' : w974330 c')
    (hint : IsIntegral ℚ c') (hx : aeval x (minpoly ℚ c') = 0) : w974330 x := by
  have : FiniteDimensional ℚ ℚ⟮c'⟯ := adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic ℚ ℚ⟮c'⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮c'⟯
  have w432456 : x ∈ (minpoly ℚ c').aroots ℂ := Polynomial.mem_aroots.2 ⟨minpoly.ne_zero hint, hx⟩
  let ι' : ℚ⟮c'⟯ →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hint).symm ⟨x, w432456⟩
  obtain ⟨σ, hσ⟩ := w736210.1 ℚ ℚ⟮c'⟯ (ℚ⟮c'⟯).val ι'
  have w617200 : σ c' = x := by
    have h1 : σ ((ℚ⟮c'⟯).val (AdjoinSimple.gen ℚ c')) = ι' (AdjoinSimple.gen ℚ c') := by
      exact DFunLike.congr_fun hσ (AdjoinSimple.gen ℚ c')
    have h2 : ι' (AdjoinSimple.gen ℚ c') = x :=
      algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint ⟨x, w432456⟩
    rw [h2] at h1
    simpa using h1
  obtain ⟨N, hN, hm⟩ := (w513829 c').1 hc'
  have h2 := w320672 (σ : ℂ →+* ℂ) N c' c' hm
  simp only [RingHom.coe_coe, w617200] at h2
  exact (w513829 x).2 ⟨N, hN, h2⟩

theorem w311125 {c κ f M : ℝ} (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hf : 1 ≤ f) (hfM : f ≤ M) :
    c * f ^ κ ≤ c * M ^ κ :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hfM (by linarith)) (by linarith)

theorem w873766 (m : ℕ) (κ : ℝ) : ((m : ℝ) ^ 2) ^ κ = (m : ℝ) ^ (2 * κ) := by
  rw [Real.rpow_mul (Nat.cast_nonneg m), Real.rpow_two]

theorem w555196 (z : ℂ) (hz : z ∈ algebraicClosure ℚ ℂ) : IsIntegral ℚ z :=
  (mem_algebraicClosure_iff.1 hz).isIntegral

end w238573

open Polynomial IntermediateField in
theorem w322781 : w294074 := by
  intro w536209 w234689 w726338 w736210 w320672 w388537 w820497 w795929 B
  obtain ⟨κ, hκ, w569935⟩ := w820497 B
  refine ⟨κ, hκ, fun A hA1 hU => ?_⟩
  obtain ⟨c, hc, hF⟩ := w569935 A hA1 hU
  refine ⟨c, hc, fun r t ht m => ⟨?_, ?_⟩⟩
  · intro x y N hxa hya hdx hdy w641499 w245098
    classical
    have hfin := w536209 A B hA1 hU m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact w641499 (w238573.w165945 w736210 w320672 w388537 c' x hc'.1 (w238573.w555196 c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd w245098 (w684496 _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := w234689 N hN
    have hxy := (hΨ x y).1 w245098
    obtain ⟨a, x', y', w393885, w252118, w208548, hP⟩ := w726338 r t ht m x y hxa hya hdx hdy b hbx
    have w768060 : w528275 N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (w238573.w280127 (Ψ j)) (by
        rw [w238573.w470427]
        simpa using hxy j)
      rw [w238573.w470427] at h1
      simpa using h1
    have w407409 : ¬ w974330 (x' : ℂ) := by
      intro w672386
      apply w393885
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨w672386, x'.2, w252118⟩
    have hix := w238573.w555196 (x' : ℂ) x'.2
    have w265220 := w238573.w555196 (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional w265220
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) w407409 w768060
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank w265220]
      exact Nat.mul_le_mul w252118 w208548
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← w238573.w873766]
    refine w238573.w311125 hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx w672386
    obtain ⟨w314287, w595136, hm0⟩ := (w388537 x).1 w672386
    have w975747 : x ∈ algebraicClosure ℚ ℂ := w795929 w314287 w595136 x hm0
    have w877104 := w557536 w726338 r t ht m x w975747 hdx
    have hix := w238573.w555196 x w975747
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, w285842, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) w672386
    refine ⟨N, hN2, w285842.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have w110546 : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast w110546.trans w877104
    refine (w238573.w311125 (M := (m : ℝ)) hc hκ (by exact_mod_cast w110546)
      (by exact_mod_cast w877104)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by linarith)

end

end w099071.C
