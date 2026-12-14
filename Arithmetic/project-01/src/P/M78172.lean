module
public import P.M33885

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

private theorem w276690 {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) (t : S) (r : σ → S) :
    aeval (fun c => t * r c) P = t ^ e * aeval r P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = e := by
    have := hP (mem_support_iff.mp hd)
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] using this
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w941907 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (P : MvPolynomial (w935068 g M) L) :
    ((aeval (w944897 hM ρ) P : w508860 hM ρ) : F) =
      aeval (fun c => ρ (X c) / ρ (X (w450659 hM))) P := by
  change (w508860 hM ρ).val (aeval (w944897 hM ρ) P) = _
  rw [comp_aeval_apply]
  rfl

private theorem w018896 {L : Type} [Field L] (hM : 0 < M) {F : Type}
    [Field F] [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F)
    (h0 : ρ (X (w450659 hM)) ≠ 0) {P : MvPolynomial (w935068 g M) L} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    ρ P = ρ (X (w450659 hM)) ^ e *
      ((aeval (w944897 hM ρ) P : w508860 hM ρ) : F) := by
  rw [w941907, ← w276690 hP]
  simp_rw [mul_div_cancel₀ _ h0]
  exact DFunLike.congr_fun (aeval_unique ρ) P

private theorem w961407 {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (w935068 g M) L →ₐ[L] F) :
    IntermediateField.adjoin L (Set.range (w944897 hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (w508860 hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem w704879 : w195870 := by
  intro hTop g M hM L _ y F _ _ ρ b A B e x hA hB w574023 w759598 hyb h0 hx
  classical
  have w190548 := w018896 hM ρ h0 hA
  have hBe := w018896 hM ρ h0 hB
  have ha : (aeval (w944897 hM ρ) A : w508860 hM ρ) ≠ 0 := by
    intro h
    apply w574023
    rw [w190548, h, IntermediateField.coe_zero, mul_zero]
  have hb : (aeval (w944897 hM ρ) B : w508860 hM ρ) ≠ 0 := by
    intro h
    apply w759598
    rw [hBe, h, IntermediateField.coe_zero, mul_zero]
  have hy : algebraMap L (w508860 hM ρ) (y b ^ 2) ≠ 0 :=
    (map_ne_zero _).mpr (pow_ne_zero 2 hyb)
  have hS : IntermediateField.adjoin L
      ((Finset.univ.image (w944897 hM ρ) : Finset (w508860 hM ρ)) :
        Set (w508860 hM ρ)) = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact w961407 hM ρ
  obtain ⟨m, w721131, hcoeff⟩ := hTop L (w508860 hM ρ) g _ hS x
    (aeval (w944897 hM ρ) B /
      (aeval (w944897 hM ρ) A * algebraMap L (w508860 hM ρ) (y b ^ 2)))
    hx (div_ne_zero hb (mul_ne_zero ha hy))
  refine ⟨m, w721131, ?_⟩
  have hcoe : ((algebraMap L (w508860 hM ρ) (y b ^ 2) : w508860 hM ρ) : F) =
      algebraMap L F (y b ^ 2) := rfl
  rw [hcoeff, w190548, hBe, IntermediateField.coe_div, IntermediateField.coe_mul, hcoe, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero e h0)]

end w439130.w611278
