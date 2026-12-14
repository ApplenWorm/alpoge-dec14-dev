module
public import P.M87805

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Module

private lemma w159733 (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] :
    Real.log |(discr L' : ℝ)| = finrank L L' * Real.log |(discr L : ℝ)| +
      Real.log (Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) : ℝ) := by
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow L (𝓞 L) L' (𝓞 L')
  have h1 : |(discr L' : ℝ)| = ((discr L').natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h2 : |(discr L : ℝ)| = ((discr L).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hD : ((discr L).natAbs : ℝ) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.mpr (discr_ne_zero L)
  have hA : (Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) : ℝ) ≠ 0 := by
    intro h0
    have w918091 : Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) = 0 := by exact_mod_cast h0
    have : (discr L').natAbs = 0 := by rw [h, w918091, zero_mul]
    exact discr_ne_zero L' (Int.natAbs_eq_zero.mp this)
  rw [h1, h2, h, Nat.cast_mul, Nat.cast_pow, Real.log_mul hA (pow_ne_zero _ hD), Real.log_pow]
  ring

private lemma w312887 (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : 𝓞 L') (hx : IntermediateField.adjoin L {(x : L')} = ⊤) :
    (Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) : ℝ) ≤
      |Algebra.norm ℚ (Polynomial.aeval (x : L')
        (Polynomial.derivative (minpoly L (x : L'))))| := by
  have w859824 : IsIntegral (𝓞 L) x := IsIntegralClosure.isIntegral (𝓞 L) L' x
  have hxL : IsIntegral L (x : L') := Algebra.IsIntegral.isIntegral _
  have hadj : Algebra.adjoin L {algebraMap (𝓞 L') L' x} = ⊤ := by
    have := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxL.isAlgebraic
    rw [hx, IntermediateField.top_toSubalgebra] at this
    exact this.symm
  set e : 𝓞 L' := Polynomial.aeval x (Polynomial.derivative (minpoly (𝓞 L) x)) with he
  have hmem : e ∈ differentIdeal (𝓞 L) (𝓞 L') :=
    aeval_derivative_mem_differentIdeal (𝓞 L) L L' x hadj
  have hcoe : (e : L') = Polynomial.aeval (x : L')
      (Polynomial.derivative (minpoly L (x : L'))) := by
    have : (x : L') = algebraMap (𝓞 L') L' x := rfl
    rw [this, minpoly.isIntegrallyClosed_eq_field_fractions L L' w859824, Polynomial.derivative_map,
      Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
  have w713276 : (e : L') ≠ 0 := by
    rw [hcoe]
    exact (Algebra.IsSeparable.isSeparable L (x : L')).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have he0 : e ≠ 0 := fun h0 => w713276 (by rw [h0]; rfl)
  have hle : Ideal.span {e} ≤ differentIdeal (𝓞 L) (𝓞 L') :=
    (Ideal.span_singleton_le_iff_mem _).mpr hmem
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_singleton] at hdvd
  have hnz : (Algebra.norm ℤ e).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr ((Algebra.norm_ne_zero_iff).mpr he0)
  have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hnz) hdvd
  have hnorm : ((Algebra.norm ℤ e : ℤ) : ℚ) = Algebra.norm ℚ (e : L') :=
    Algebra.coe_norm_int e
  calc (Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) : ℝ) ≤ ((Algebra.norm ℤ e).natAbs : ℝ) := by
        exact_mod_cast hle'
    _ = |((Algebra.norm ℚ (e : L') : ℚ) : ℝ)| := by
        rw [← hnorm, Nat.cast_natAbs, Int.cast_abs]; push_cast; rfl
    _ = _ := by rw [hcoe]; push_cast; rfl

private lemma w911159 {L L' : Type} [Field L] [Field L'] [Algebra L L']
    [FiniteDimensional L L'] [CharZero L] (pb : PowerBasis L L') (σ : L →+* ℂ) {B : ℝ}
    (hB1 : 1 ≤ B) (hB : ∀ τ : L' →+* ℂ, τ.comp (algebraMap L L') = σ → ‖τ pb.gen‖ ≤ B) :
    ‖σ (Algebra.discr L pb.basis)‖ ≤ (2 * B) ^ (2 * finrank L L' ^ 2) := by
  classical
  let _ : Algebra L ℂ := σ.toAlgebra
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (L' →ₐ[L] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  let e : Fin pb.dim ≃ (L' →ₐ[L] ℂ) := Fintype.equivOfCardEq hcard
  have h := Algebra.discr_powerBasis_eq_prod L ℂ pb e
  have hσ : algebraMap L ℂ = σ := rfl
  rw [hσ] at h
  rw [h, norm_prod]
  have hb : ∀ k, ‖e k pb.gen‖ ≤ B := fun k => hB _ (e k).comp_algebraMap
  have h2B : 1 ≤ 2 * B := by linarith
  have hfac : ∀ i j, ‖(e j pb.gen - e i pb.gen) ^ 2‖ ≤ (2 * B) ^ 2 := by
    intro i j
    rw [norm_pow]
    gcongr
    calc ‖e j pb.gen - e i pb.gen‖ ≤ ‖e j pb.gen‖ + ‖e i pb.gen‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hb j) (hb i)
      _ = 2 * B := by ring
  have hdim : pb.dim = finrank L L' := pb.finrank.symm
  calc ∏ i, ‖∏ j ∈ Finset.Ioi i, (e j pb.gen - e i pb.gen) ^ 2‖
      ≤ ∏ _i : Fin pb.dim, ((2 * B) ^ 2) ^ pb.dim := by
        gcongr with i hi
        rw [norm_prod]
        calc ∏ j ∈ Finset.Ioi i, ‖(e j pb.gen - e i pb.gen) ^ 2‖
            ≤ ∏ _j ∈ Finset.Ioi i, (2 * B) ^ 2 := by
              gcongr with j hj
              exact hfac i j
          _ = ((2 * B) ^ 2) ^ (Finset.Ioi i).card := Finset.prod_const _
          _ ≤ ((2 * B) ^ 2) ^ pb.dim :=
              pow_le_pow_right₀ (one_le_pow₀ h2B)
                (by simpa using Finset.card_le_univ (Finset.Ioi i))
    _ = (2 * B) ^ (2 * finrank L L' ^ 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul, hdim]
        ring_nf

private lemma w510221 (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L') (hx : IntermediateField.adjoin L {x} = ⊤)
    (B : InfinitePlace L → ℝ) (hB1 : ∀ w, 1 ≤ B w)
    (hB : ∀ τ : L' →+* ℂ, ‖τ x‖ ≤ B (InfinitePlace.mk (τ.comp (algebraMap L L')))) :
    Real.log |Algebra.norm ℚ (Polynomial.aeval x (Polynomial.derivative (minpoly L x)))| ≤
      2 * (finrank L L' : ℝ) ^ 2 * ∑ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) := by
  classical
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hxi : IsIntegral L x := Algebra.IsIntegral.isIntegral x
  have hadj : Algebra.adjoin L {x} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxi.isAlgebraic, hx]
    rfl
  let pb : PowerBasis L L' := PowerBasis.ofAdjoinEqTop' hxi hadj
  have hgen : pb.gen = x := PowerBasis.ofAdjoinEqTop'_gen hxi hadj
  set a := Polynomial.aeval x (Polynomial.derivative (minpoly L x)) with ha
  set b := Algebra.norm L a with hb
  have hnorm : Algebra.norm ℚ a = Algebra.norm ℚ b := by rw [hb, Algebra.norm_norm]
  have hdisc : Algebra.discr L pb.basis = (-1) ^ (pb.dim * (pb.dim - 1) / 2) * b := by
    rw [Algebra.discr_powerBasis_eq_norm, hgen, pb.finrank]
  have hw : ∀ w : InfinitePlace L, w b ≤ (2 * B w) ^ (2 * finrank L L' ^ 2) := by
    intro w
    have h1 := w911159 pb w.embedding (hB1 w) fun τ hτ => by
      have := hB τ
      rwa [hτ, InfinitePlace.mk_embedding, ← hgen] at this
    rw [hdisc, map_mul, norm_mul, map_pow, map_neg, map_one, norm_pow, norm_neg, norm_one, one_pow,
      one_mul] at h1
    rwa [← InfinitePlace.norm_embedding_eq]
  have hrhs : 0 ≤ 2 * (finrank L L' : ℝ) ^ 2 *
      ∑ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) := by
    refine mul_nonneg (by positivity)
      (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) ?_)
    have := Real.log_nonneg (hB1 w)
    linarith
  rw [hnorm]
  by_cases w055743 : b = 0
  · simpa [w055743] using hrhs
  have hpos : ∀ w : InfinitePlace L, 0 < w b := fun w => w.pos_iff.mpr w055743
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm,
    Real.log_prod fun w _ => pow_ne_zero _ (hpos w).ne', Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Real.log_pow]
  have hB0 : 0 < B w := lt_of_lt_of_le one_pos (hB1 w)
  have w463900 : Real.log (w b) ≤ 2 * (finrank L L' : ℝ) ^ 2 * (1 + Real.log (B w)) := by
    calc Real.log (w b) ≤ Real.log ((2 * B w) ^ (2 * finrank L L' ^ 2)) :=
          Real.log_le_log (hpos w) (hw w)
      _ = 2 * (finrank L L' : ℝ) ^ 2 * (Real.log 2 + Real.log (B w)) := by
          rw [Real.log_pow, Real.log_mul two_ne_zero hB0.ne']
          push_cast
          ring
      _ ≤ 2 * (finrank L L' : ℝ) ^ 2 * (1 + Real.log (B w)) := by
          have := Real.log_two_lt_d9
          gcongr
          linarith
  calc (w.mult : ℝ) * Real.log (w b)
        ≤ w.mult * (2 * (finrank L L' : ℝ) ^ 2 * (1 + Real.log (B w))) :=
        mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _)
    _ = 2 * (finrank L L' : ℝ) ^ 2 * ((w.mult : ℝ) * (1 + Real.log (B w))) := by ring

theorem w391390 (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L') (w314189 : IsIntegral ℤ x)
    (hx : IntermediateField.adjoin L {x} = ⊤) (B : InfinitePlace L → ℝ) (hB1 : ∀ w, 1 ≤ B w)
    (hB : ∀ τ : L' →+* ℂ, ‖τ x‖ ≤ B (InfinitePlace.mk (τ.comp (algebraMap L L')))) :
    Real.log |(discr L' : ℝ)| ≤ finrank L L' * Real.log |(discr L : ℝ)| +
      2 * (finrank L L' : ℝ) ^ 2 * ∑ w : InfinitePlace L, (w.mult : ℝ) * (1 + Real.log (B w)) := by
  have hD := w159733 L L'
  have hdiff := w312887 L L' ⟨x, w314189⟩ hx
  rw [Rat.cast_abs] at hdiff
  have hnorm := w510221 L L' x hx B hB1 hB
  have hpos : (0 : ℝ) < Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 L')) := by
    have : differentIdeal (𝓞 L) (𝓞 L') ≠ ⊥ := differentIdeal_ne_bot
    exact_mod_cast Nat.pos_of_ne_zero (fun h => this (Ideal.absNorm_eq_zero_iff.1 h))
  have w048613 := (Real.log_le_log hpos hdiff).trans hnorm
  linarith

end w439130.w611278
