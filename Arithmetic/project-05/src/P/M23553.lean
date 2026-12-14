module
public import P.M44658

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999.w859968
open MvPolynomial w439130.V.w052580

theorem w906707 {L K : Type} [Field L] {_ : Algebra ℚ L} [Field K] [CharZero K] (P : w209440 K)
    (e : L ≃+* K) (t : Fin 2 → L) (het : ∀ l, e (t l) = ![P.x, P.y] l) (m : ℕ) (φ : Fin 3 → K)
    (hind : AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0])
    (hreg : ∀ i (O : ValuationSubring K), w534333 O → P.w317210 O m (φ i)) :
    w736076 ℚ m t fun i => e.symm (φ i) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have ht : t = ![t 0, t 1] := funext fun l => by fin_cases l <;> rfl
  have w060712 : IsTranscendenceBasis ℚ t := by
    have := w001919 e.symm (w800022 P)
    convert this using 1
    funext l
    simp [← het l]
  have w906652 : ∀ z : L, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![t 0, t 1])) z := fun z => by
    rw [← ht]
    exact w060712.isAlgebraic_field.isAlgebraic z
  let D₁ := w798836 e P.D₁
  let D₂ := w798836 e P.D₂
  have hd : D₁ (t 0) = 1 ∧ D₁ (t 1) = 0 ∧ D₂ (t 0) = 0 ∧ D₂ (t 1) = 1 := by
    simp only [D₁, D₂, w694425, het, Matrix.cons_val_zero, Matrix.cons_val_one, P.dual.1, P.dual.2.1,
      P.dual.2.2.1, P.dual.2.2.2, map_one, map_zero, and_self]
  set f : Fin 3 → L := fun i => e.symm (φ i) with hf
  have w018247 : φ 0 ≠ 0 := fun h => by
    have := hind.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    simp [h] at this
  have w029106 : f 0 ≠ 0 := by simpa [f] using w018247
  have hW : w172914 ℚ 2 t = w172914 ℚ 2 ![t 0, t 1] := congrArg _ ht
  refine ⟨⟨?_, fun i => f i.succ / f 0, ?_, fun i => ?_⟩, fun i O hO => ?_⟩
  · beta_reduce
    rw [hW]
    exact w119602 (t 0) (t 1) D₁ D₂ hd m (f 0) w029106
  · refine w111149 e ?_
    convert hind using 1
    funext i
    fin_cases i <;> simp [f, map_div₀]
  · beta_reduce
    rw [smul_smul, div_mul_cancel₀ _ w029106]
  · obtain ⟨-, w713276, z, -, hz⟩ := hO
    have w157548 : w534333 (O.comap (e.symm : K →+* L)) := by
      refine ⟨fun w578022 => w713276 (ValuationSubring.ext O ⊤ fun l => ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩),
        e (z 0), fun p hp => ?_⟩
      · have : e l ∈ O.comap (e.symm : K →+* L) := w578022 ▸ ValuationSubring.mem_top _
        simpa using ValuationSubring.mem_comap.1 this
      · rw [w176668]
        have hP : p.toMvPolynomial (0 : Fin (2 - 1)) ≠ 0 := fun h =>
          hp (Polynomial.toMvPolynomial_injective _ (h.trans (map_zero _).symm))
        convert hz _ hP using 2
        rw [w590254, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply, Polynomial.toMvPolynomial,
          ← Polynomial.aeval_algHom_apply, aeval_X]
    obtain ⟨u, hu, v, w573381, c, hc, hφc⟩ := hreg i _ w157548
    rw [ValuationSubring.mem_comap] at hu w573381 hc
    refine ⟨1, fun _ => e.symm c, fun _ _ => ![e.symm u, e.symm v], fun _ => hc, fun _ _ j => ?_, ?_⟩
    · fin_cases j
      exacts [hu, w573381]
    · rw [Fin.sum_univ_one]
      beta_reduce
      rw [w821819 (t 0) (t 1) D₁ D₂ hd w906652 (e.symm u) (e.symm v), w107401, hW, smul_smul]
      congr 1
      simp only [f, hφc, map_mul, map_pow, w209440.v511422, map_sub, D₁, D₂, w694425, RingEquiv.apply_symm_apply]

end w439130.v648205.w308999.w859968
