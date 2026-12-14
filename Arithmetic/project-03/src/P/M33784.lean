module
public import P.M00393

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w596350
open Dual Polynomial

private theorem w877638 {R F : Type} [CommRing R] [Field F] [CharZero F] [Algebra R F]
    (D : Derivation R F F) (K : Subfield F) (K₀ : IntermediateField ℚ F) (hK₀ : ∀ c ∈ K₀, c ∈ K ∧ D c ∈ K) {y : F}
    (hy : y ∈ K) (halg : IsAlgebraic K₀ y) : D y ∈ K := by
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap ℚ K₀).injective
  have w920414 : ∀ p : K₀[X], aeval y p ∈ K ∧ D (aeval y p) - aeval y (derivative p) * D y ∈ K := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
      have e : D (aeval y (p + q)) - aeval y (derivative (p + q)) * D y =
          (D (aeval y p) - aeval y (derivative p) * D y) + (D (aeval y q) - aeval y (derivative q) * D y) := by
        simp only [map_add, derivative_add]
        ring
      rw [e]
      exact add_mem hp.2 hq.2
    | monomial n c =>
      have hc := hK₀ c c.2
      refine ⟨?_, ?_⟩
      · rw [aeval_monomial]
        exact mul_mem hc.1 (pow_mem hy n)
      · have e : D (aeval y (monomial n c)) - aeval y (derivative (monomial n c)) * D y =
            y ^ n * D (algebraMap K₀ F c) := by
          rw [derivative_monomial, aeval_monomial, aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow]
          simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
          ring
        rw [e]
        exact mul_mem (pow_mem hy n) hc.2
  have hint : IsIntegral K₀ y := halg.isIntegral
  have hm := (w920414 (minpoly K₀ y)).2
  rw [minpoly.aeval, map_zero, zero_sub] at hm
  have w713276 : aeval y (derivative (minpoly K₀ y)) ≠ 0 :=
    (PerfectField.separable_of_irreducible (minpoly.irreducible hint)).aeval_derivative_ne_zero (minpoly.aeval K₀ y)
  have e : D y = (aeval y (derivative (minpoly K₀ y)))⁻¹ * -(-(aeval y (derivative (minpoly K₀ y)) * D y)) := by
    rw [neg_neg, ← mul_assoc, inv_mul_cancel₀ w713276, one_mul]
  rw [e]
  exact mul_mem (inv_mem (w920414 (derivative (minpoly K₀ y))).1) (neg_mem hm)

public theorem w933304 : w914115 := by
  intro w768197 _ F _ _ K g φ x f hφ hx hf hB
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap w687479 F).injective
  obtain ⟨hmul, hind, hbasis⟩ := w768197 w687479 F g f
  obtain ⟨-, -, D, hD⟩ := hbasis hB
  have hli : LinearIndependent F fun j => KaehlerDifferential.D w687479 F (f j) := by
    by_contra h
    apply hind.1 hB.1
    rw [v489398, AlternatingMap.map_linearDependent _ _ h, smul_zero]
  have hδ : ∀ j k, D j (f k) ∈ K := by
    intro j k
    have h0 := Fintype.linearIndependent_iff.1 hli (fun j => D j (f k) - if j = k then 1 else 0) (by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [← hD]
      exact sub_self _) j
    rw [sub_eq_zero] at h0
    rw [h0]
    split_ifs
    exacts [one_mem K, zero_mem K]
  let K₀ : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range f)
  have hK₀ : ∀ j, ∀ c ∈ K₀, c ∈ K ∧ D j c ∈ K := by
    intro j c hc
    induction hc using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      exact ⟨hf k, hδ j k⟩
    | algebraMap q =>
      have e : algebraMap ℚ F q = algebraMap w687479 F (q : w687479) := by
        rw [eq_ratCast (algebraMap ℚ F), map_ratCast]
      refine ⟨?_, ?_⟩
      · rw [eq_ratCast (algebraMap ℚ F)]
        exact SubfieldClass.ratCast_mem K q
      · rw [e, Derivation.map_algebraMap]
        exact zero_mem K
    | add y z _ _ hy hz =>
      exact ⟨add_mem hy.1 hz.1, by rw [map_add]; exact add_mem hy.2 hz.2⟩
    | inv y _ hy =>
      refine ⟨inv_mem hy.1, ?_⟩
      rw [Derivation.leibniz_inv, smul_eq_mul]
      exact mul_mem (neg_mem (pow_mem (inv_mem hy.1) 2)) hy.2
    | mul y z _ _ hy hz =>
      refine ⟨mul_mem hy.1 hz.1, ?_⟩
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hy.1 hz.2) (mul_mem hz.1 hy.2)
  have halg : ∀ y : F, IsAlgebraic K₀ y := by
    intro y
    have h1 : IsAlgebraic (IntermediateField.adjoin w687479 (Set.range f)) y := by
      haveI := hB.2
      exact (Algebra.IsIntegral.isIntegral y).isAlgebraic
    have h2 := IntermediateField.isAlgebraic_adjoin_iff.1 h1
    have hQ : AlgebraicIndependent ℚ f := hB.1.restrictScalars (K := w687479) (algebraMap ℚ w687479).injective
    have h3 : ¬AlgebraicIndependent ℚ fun o : Option (Fin g) => o.elim y f := fun h =>
      (AlgebraicIndependent.option_iff.1 (h.extendScalars w687479)).2 h2
    rw [AlgebraicIndependent.option_iff] at h3
    exact IntermediateField.isAlgebraic_adjoin_iff.2 (not_not.1 fun h => h3 ⟨hQ, h⟩)
  have w252782 : ∀ i j, D j (x i) ∈ K := fun i j =>
    w877638 (D j) K K₀ (hK₀ j) (hx i) (halg (x i))
  let a : Matrix (Fin g) (Fin g) K := fun i j => ⟨D j (x i), w252782 i j⟩
  refine ⟨φ * (K.subtype.mapMatrix a).det, mul_mem hφ ?_, hmul φ x (K.subtype.mapMatrix a) fun i => hD (x i)⟩
  rw [← RingHom.map_det]
  exact a.det.2

end w439130.w611278.w561494.w596350
