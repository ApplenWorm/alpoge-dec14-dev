import P.M38922

namespace w823596

open NumberField IsDedekindDomain Module Real

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

private theorem w063674 [Algebra F E] {v : Ideal (𝓞 F)} [v.IsMaximal] (P Q : Ideal (𝓞 E))
    (hPQ : IsCoprime P Q) (hP : P * Q = v.map (algebraMap (𝓞 F) (𝓞 E))) (hT : P ≠ ⊤) {p : ℕ} (hp : p.Prime)
    (m : (p : 𝓞 F) ∈ v) (l : finrank F E < p) : ¬ P ∣ differentIdeal (𝓞 F) (𝓞 E) := by
  let : Field (𝓞 F ⧸ v) := Ideal.Quotient.field v
  let : Algebra (𝓞 F ⧸ v) (𝓞 E ⧸ P) := Ideal.Quotient.algebraQuotientOfLEComap (by
    rw [← Ideal.map_le_iff_le_comap, ← hP]
    exact Ideal.mul_le_left)
  let : Algebra (𝓞 F ⧸ v) (𝓞 E ⧸ Q) := Ideal.Quotient.algebraQuotientOfLEComap (by
    rw [← Ideal.map_le_iff_le_comap, ← hP]
    exact Ideal.mul_le_right)
  have : IsScalarTower (𝓞 F) (𝓞 F ⧸ v) (𝓞 E ⧸ P) := .of_algebraMap_eq' rfl
  have : IsScalarTower (𝓞 F) (𝓞 F ⧸ v) (𝓞 E ⧸ Q) := .of_algebraMap_eq' rfl
  have : Module.Finite (𝓞 F ⧸ v) (𝓞 E ⧸ P) := .of_restrictScalars_finite (𝓞 F) _ _
  have : Module.Finite (𝓞 F ⧸ v) (𝓞 E ⧸ Q) := .of_restrictScalars_finite (𝓞 F) _ _
  let e : (𝓞 E ⧸ v.map (algebraMap (𝓞 F) (𝓞 E))) ≃ₐ[𝓞 F ⧸ v] ((𝓞 E ⧸ P) × 𝓞 E ⧸ Q) :=
    { __ := (Ideal.quotEquivOfEq hP.symm).trans (Ideal.quotientMulEquivQuotientProd P Q hPQ),
      commutes' := Quotient.ind fun _ => rfl }
  have : Nontrivial (𝓞 E ⧸ P) := Ideal.Quotient.nontrivial_iff.2 hT
  have hpos : 0 < finrank (𝓞 F ⧸ v) (𝓞 E ⧸ P) := finrank_pos
  have hle : finrank (𝓞 F ⧸ v) (𝓞 E ⧸ P) ≤ finrank F E := by
    rw [← Ideal.finrank_quotient_map (S := 𝓞 E) v F E, e.toLinearEquiv.finrank_eq, finrank_prod]
    exact Nat.le_add_right _ _
  have : CharP (𝓞 F ⧸ v) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (Ideal.Quotient.mk v), Ideal.Quotient.eq_zero_iff_mem]
    exact m)
  have hx : Algebra.trace (𝓞 F ⧸ v) (𝓞 E ⧸ P) 1 ≠ 0 := by
    rw [← map_one (algebraMap (𝓞 F ⧸ v) (𝓞 E ⧸ P)), Algebra.trace_algebraMap, nsmul_one, Ne,
      CharP.cast_eq_zero_iff _ p]
    exact fun h => absurd (Nat.le_of_dvd hpos h) (by omega)
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e.symm (1, 0))
  refine not_dvd_differentIdeal_of_intTrace_not_mem (𝓞 F) P Q hP y ?_ ?_
  · have := congr((e $hy).2)
    simp at this
    simpa [e, Ideal.Quotient.eq_zero_iff_mem] using this
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Algebra.trace_quotient_eq_of_isDedekindDomain,
      hy, Algebra.trace_eq_of_algEquiv, Algebra.trace_prod_apply]
    simpa using hx

theorem w780286 [Algebra F E] (w : HeightOneSpectrum (𝓞 E)) {p : ℕ} (hp : p.Prime)
    (m : (p : 𝓞 E) ∈ w.asIdeal) (l : finrank F E < p) :
    ¬ w.asIdeal ^ w.asIdeal.ramificationIdx (𝓞 F) ∣ differentIdeal (𝓞 F) (𝓞 E) := by
  let v : Ideal (𝓞 F) := w.asIdeal.under (𝓞 F)
  have hw : w.asIdeal.IsMaximal := w.isMaximal
  have w573381 : v.IsMaximal := Ideal.IsMaximal.under (𝓞 F) w.asIdeal
  have hvp : (p : 𝓞 F) ∈ v := by simpa [v, Ideal.under, Ideal.mem_comap] using m
  have w961853 : v ≠ ⊥ := fun h => hp.ne_zero (by simpa [h] using hvp)
  have w428092 : v.map (algebraMap (𝓞 F) (𝓞 E)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot w961853
  obtain ⟨Q, hQ, h⟩ := Ideal.eq_prime_pow_mul_coprime w428092 w.asIdeal
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count v w.asIdeal w428092] at h
  have he : w.asIdeal.ramificationIdx (𝓞 F) ≠ 0 := (Ideal.ramificationIdx_pos _ _).ne'
  refine w063674 _ Q (Ideal.isCoprime_iff_sup_eq.2 hQ).pow_left h.symm ?_ hp hvp l
  exact fun ht => hw.ne_top (top_le_iff.1 (ht ▸ Ideal.pow_le_self he))

end w823596
