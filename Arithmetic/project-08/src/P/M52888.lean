module
public import P.M73293

@[expose] public section

namespace w387988

open NumberField Height Module w351061 Ideal

variable {F : Type} [Field F] [NumberField F]

private lemma w339902 (σ : 𝓞 F ≃+* 𝓞 F) (I : Ideal (𝓞 F)) :
    (I.map σ).absNorm = I.absNorm := by
  rw [absNorm_eq_index, absNorm_eq_index, ← comap_symm]
  exact AddSubgroup.index_comap_of_surjective I.toAddSubgroup (f := (σ.symm : 𝓞 F →+ 𝓞 F))
    σ.symm.surjective

private lemma w760720 {ι : Type} (τ : F ≃ₐ[ℚ] F) (y : ι → F) :
    ∏ w : InfinitePlace F, (⨆ i, w (τ (y i))) ^ w.mult =
      ∏ w : InfinitePlace F, (⨆ i, w (y i)) ^ w.mult := by
  refine Fintype.prod_equiv (MulAction.toPerm τ.symm) _ _ fun w ↦ ?_
  change _ = (⨆ i, (τ.symm • w) (y i)) ^ (τ.symm • w).mult
  rw [InfinitePlace.mult, InfinitePlace.mult, InfinitePlace.isReal_smul_iff]
  simp

private lemma w012650 {ι : Type} [Finite ι] {z : ι → 𝓞 F}
    (hz : z ≠ 0) :
    ∏ᶠ v : FinitePlace F, ⨆ i, v (z i) = ((span (Set.range z)).absNorm : ℝ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (absNorm_mul_finprod_finitePlace_eq_one hz)

private lemma w049862 {ι : Type} [Finite ι] (τ : F ≃ₐ[ℚ] F) {y : ι → 𝓞 F}
    (hy : y ≠ 0) :
    mulHeight (fun i ↦ τ (y i : F)) = mulHeight (fun i ↦ (y i : F)) := by
  set σ := RingOfIntegers.mapRingEquiv (τ : F ≃+* F)
  have hσ : σ ∘ y ≠ 0 :=
    fun h ↦ hy (funext fun i ↦ σ.injective (by simpa using congrFun h i))
  have h₁ : (fun i ↦ τ (y i : F)) = fun i ↦ ((σ ∘ y) i : F) := rfl
  have w713276 {z : ι → 𝓞 F} (hz : z ≠ 0) : (fun i ↦ (z i : F)) ≠ 0 := fun h ↦
    hz (funext fun i ↦ RingOfIntegers.coe_injective (by simpa using congrFun h i))
  rw [h₁, NumberField.mulHeight_eq (w713276 hσ), NumberField.mulHeight_eq (w713276 hy),
    w012650 hσ, w012650 hy, Set.range_comp, ← map_span,
    w339902]
  congr 1
  exact w760720 τ fun i ↦ (y i : F)

theorem w552640 : w239727 := by
  intro F _ _ τ x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hy : ![a, b] ≠ 0 := fun h ↦
    mem_nonZeroDivisors_iff_ne_zero.mp hb (by simpa using congrFun h 1)
  have key := w049862 τ hy
  simp only [ht, logHeight₁_eq_log_mulHeight₁, map_div₀, mulHeight₁_div_eq_mulHeight]
  congr 2
  convert key using 2 <;> ext i <;> fin_cases i <;> rfl

end w387988
