module
public import P.M09767

@[expose] public section

noncomputable section
namespace w439130.w364882.w740349.w879957
open MvPolynomial w439130.V.w618655

variable {K : Type} [Field K] [CharZero K] {d : ℕ}

abbrev v573760 (ζ : K) : IntermediateField ℚ K := IntermediateField.adjoin ℚ {ζ}

theorem w056419 {ζ : K} {t : Fin d → K} (hζ : IsAlgebraic ℚ ζ)
    (ht : AlgebraicIndependent ℚ t) : AlgebraicIndependent (v573760 ζ) t := by
  have := IntermediateField.isAlgebraic_adjoin_simple hζ.isIntegral
  exact ht.extendScalars _

theorem w523950 {ζ : K} (hζ : IsAlgebraic ℚ ζ) (t : Fin d → K)
    (q : MvPolynomial (Fin d) (v573760 ζ)) : aeval t q ∈ w978860 (fun o : Option (Fin d) => o.elim ζ t) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IntermediateField.algebraMap_apply]
    have ha : (a : K) ∈ Algebra.adjoin ℚ {ζ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζ]
      exact a.2
    refine Algebra.adjoin_mono ?_ ha
    rintro _ rfl
    exact ⟨none, rfl⟩
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin ⟨some i, rfl⟩)

theorem w881898 {ζ : K} (t : Fin d → K) {x : K}
    (hx : x ∈ w978860 (fun o : Option (Fin d) => o.elim ζ t)) :
    ∃ q : MvPolynomial (Fin d) (v573760 ζ), aeval t q = x := by
  have hle : w978860 (fun o : Option (Fin d) => o.elim ζ t) ≤
      (aeval t : MvPolynomial (Fin d) (v573760 ζ) →ₐ[v573760 ζ] K).range.restrictScalars ℚ := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨o, rfl⟩
    cases o with
    | none =>
      exact ⟨C ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩, by simp⟩
    | some j => exact ⟨X j, by simp⟩
  exact (AlgHom.mem_range _).1 (hle hx)

theorem w741993 {S : Set K} (s : Finset ℕ) (r : ℕ → K)
    (hr : ∀ i ∈ s, r i ∈ IntermediateField.adjoin ℚ S) :
    ∃ e ∈ Algebra.adjoin ℚ S, e ≠ 0 ∧ ∀ i ∈ s, e * r i ∈ Algebra.adjoin ℚ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨e, he, he0, w162504⟩ := ih fun i hi => hr i (Finset.mem_insert_of_mem hi)
    obtain ⟨num, hnum, den, hden, hx⟩ :=
      IntermediateField.mem_adjoin_iff_div.1 (hr a (Finset.mem_insert_self a s))
    by_cases h0 : den = 0
    · refine ⟨e, he, he0, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hx, h0, div_zero, mul_zero]
        exact zero_mem _
      · exact w162504 i hi
    · refine ⟨e * den, mul_mem he hden, mul_ne_zero he0 h0, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · have : e * den * r i = e * num := by rw [hx]; field_simp
        rw [this]
        exact mul_mem he hnum
      · rw [mul_comm e, mul_assoc]
        exact mul_mem hden (w162504 i hi)

theorem w487254 {ζ : K} {t : Fin d → K} {p : K} (hζ : IsAlgebraic ℚ ζ)
    (ht : AlgebraicIndependent ℚ t) (q : Polynomial (MvPolynomial (Fin d) ℤ)) (hq : q.Monic)
    (hqp : q.eval₂ (aeval t).toRingHom p = 0) :
    ∃ (D : ℕ) (β : ℕ → K), 0 < D ∧ D ≤ q.natDegree ∧
      (∀ i, β i ∈ w978860 (fun o : Option (Fin d) => o.elim ζ t)) ∧
      p ^ D + ∑ i ∈ Finset.range D, β i * p ^ i = 0 ∧
      ∀ r : ℕ → K, (∀ i < D, r i ∈ gen (fun o : Option (Fin d) => o.elim ζ t)) →
        ∑ i ∈ Finset.range D, r i * p ^ i = 0 → ∀ i < D, r i = 0 := by
  classical
  have w846707 := w056419 hζ ht
  let _ : Algebra (MvPolynomial (Fin d) (v573760 ζ)) K :=
    (aeval t : MvPolynomial (Fin d) (v573760 ζ) →ₐ[v573760 ζ] K).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) (v573760 ζ)) K) := w846707
  have : Module.IsTorsionFree (MvPolynomial (Fin d) (v573760 ζ)) K :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : IsIntegrallyClosed (MvPolynomial (Fin d) (v573760 ζ)) :=
    UniqueFactorizationMonoid.instIsIntegrallyClosed
  have w428092 : ∀ Q : MvPolynomial (Fin d) (v573760 ζ),
      algebraMap (MvPolynomial (Fin d) (v573760 ζ)) K Q = aeval t Q := fun _ => rfl
  have hcomp : (algebraMap (MvPolynomial (Fin d) (v573760 ζ)) K).comp
      (MvPolynomial.map (Int.castRingHom (v573760 ζ))) = (aeval t : MvPolynomial (Fin d) ℤ →ₐ[ℤ] K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro j
      simp [w428092]
  set w735801 : Polynomial (MvPolynomial (Fin d) (v573760 ζ)) := q.map (MvPolynomial.map (Int.castRingHom _)) with w515269
  have w255358 : w735801.Monic := hq.map _
  have w454400 : Polynomial.aeval p w735801 = 0 := by
    rw [Polynomial.aeval_def, w515269, Polynomial.eval₂_map, hcomp]
    exact hqp
  have hint : IsIntegral (MvPolynomial (Fin d) (v573760 ζ)) p := ⟨w735801, w255358, w454400⟩
  set μ := minpoly (MvPolynomial (Fin d) (v573760 ζ)) p with hμ
  have hμm : μ.Monic := minpoly.monic hint
  have hdvd : ∀ P : Polynomial (MvPolynomial (Fin d) (v573760 ζ)), Polynomial.aeval p P = 0 → μ ∣ P :=
    fun P hP => minpoly.isIntegrallyClosed_dvd hint hP
  refine ⟨μ.natDegree, fun i => aeval t (μ.coeff i), minpoly.natDegree_pos hint, ?_, ?_, ?_, ?_⟩
  · calc μ.natDegree ≤ w735801.natDegree := Polynomial.natDegree_le_of_dvd (hdvd w735801 w454400) w255358.ne_zero
      _ = q.natDegree := hq.natDegree_map _
  · exact fun i => w523950 hζ t _
  · have h := minpoly.aeval (MvPolynomial (Fin d) (v573760 ζ)) p
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hμm.coeff_natDegree, one_smul] at h
    rw [add_comm, ← h]
    congr 1
  · intro r hr hsum
    obtain ⟨e, he, he0, w270717⟩ := w741993 (Finset.range μ.natDegree) r
      (fun i hi => hr i (Finset.mem_range.1 hi))
    have hQ : ∀ i, ∃ Q : MvPolynomial (Fin d) (v573760 ζ), i < μ.natDegree → aeval t Q = e * r i := by
      intro i
      by_cases hi : i < μ.natDegree
      · obtain ⟨Q, hQ⟩ := w881898 t (w270717 i (Finset.mem_range.2 hi))
        exact ⟨Q, fun _ => hQ⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose Q hQ using hQ
    set P : Polynomial (MvPolynomial (Fin d) (v573760 ζ)) :=
      ∑ i ∈ Finset.range μ.natDegree, Polynomial.monomial i (Q i) with hP
    have hcoeff : ∀ m, P.coeff m = if m < μ.natDegree then Q m else 0 := by
      intro m
      simp [hP, Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    have hPp : Polynomial.aeval p P = 0 := by
      rw [hP, map_sum]
      calc ∑ i ∈ Finset.range μ.natDegree, Polynomial.aeval p (Polynomial.monomial i (Q i))
          = ∑ i ∈ Finset.range μ.natDegree, e * (r i * p ^ i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Polynomial.aeval_monomial, w428092, hQ i (Finset.mem_range.1 hi), mul_assoc]
        _ = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]
    have hP0 : P = 0 := by
      refine Polynomial.eq_zero_of_dvd_of_degree_lt (hdvd P hPp) ?_
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [← hμ] at hm
      rw [hcoeff]
      split_ifs with h
      · omega
      · rfl
    intro i hi
    have h1 : Q i = 0 := by
      have := hcoeff i
      simp only [hi, ↓reduceIte, hP0, Polynomial.coeff_zero] at this
      exact this.symm
    have h2 := hQ i hi
    rw [h1, map_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left he0

theorem w685764 {ζ : K} {t : Fin d → K} (hζ : IsAlgebraic ℚ ζ) (ht : AlgebraicIndependent ℚ t)
    {Q : MvPolynomial (Option (Fin d)) ℤ} (hQ : aeval (fun o : Option (Fin d) => o.elim ζ t) Q = 0)
    (k : Type) [Field k] (ω : k) (hω : w738993 ζ ω) : spec k ω Q = 0 := by
  classical
  have w846707 := w056419 hζ ht
  let φ : Polynomial ℤ →+* v573760 ζ :=
    Polynomial.eval₂RingHom (Int.castRingHom _) ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  let ψ : Polynomial ℤ →+* k := Polynomial.eval₂RingHom (Int.castRingHom k) ω
  have hφ : ∀ x : Polynomial ℤ, ((φ x : v573760 ζ) : K) = Polynomial.aeval ζ x := by
    intro x
    induction x using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, IntermediateField.coe_add, ha, hb]
    | monomial n a => simp [φ, Polynomial.aeval_monomial]
  have hψ : ∀ x : Polynomial ℤ, ψ x = Polynomial.aeval ω x := by
    intro x
    simp [ψ, Polynomial.aeval_def]
  have hC : ∀ r : ℤ, (C r : MvPolynomial (Option (Fin d)) ℤ) = (r : MvPolynomial (Option (Fin d)) ℤ) := by
    intro r
    simp
  have h1 : ((aeval t : MvPolynomial (Fin d) (v573760 ζ) →ₐ[v573760 ζ] K).toRingHom.comp
      ((MvPolynomial.map φ).comp (optionEquivRight ℤ (Fin d)).toRingEquiv.toRingHom)) =
      (aeval (fun o : Option (Fin d) => o.elim ζ t) : MvPolynomial (Option (Fin d)) ℤ →ₐ[ℤ] K).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [hC, map_intCast, map_intCast]
    · intro o
      cases o with
      | none => simp [φ]
      | some j => simp
  have h2 : spec k ω Q = MvPolynomial.map ψ (optionEquivRight ℤ (Fin d) Q) := by
    have : (spec (σ := Fin d) k ω) = (MvPolynomial.map ψ).comp (optionEquivRight ℤ (Fin d)).toRingEquiv.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [hC, map_intCast, map_intCast]
      · intro o
        cases o with
        | none => simp [ψ]
        | some j => simp
    rw [this]
    rfl
  have h3 : MvPolynomial.map φ (optionEquivRight ℤ (Fin d) Q) = 0 := by
    apply w846707
    rw [map_zero]
    exact (RingHom.congr_fun h1 Q).trans hQ
  rw [h2]
  refine MvPolynomial.ext _ _ fun m => ?_
  have h5 : φ ((optionEquivRight ℤ (Fin d) Q).coeff m) = 0 := by
    rw [← MvPolynomial.coeff_map, h3]
    simp
  have w911673 : Polynomial.aeval ζ ((optionEquivRight ℤ (Fin d) Q).coeff m) = 0 := by
    rw [← hφ, h5]
    rfl
  rw [MvPolynomial.coeff_map, hψ, hω _ w911673]
  simp

end w439130.w364882.w740349.w879957
