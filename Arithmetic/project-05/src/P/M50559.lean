module
public import P.M15260
public import P.M99787
public import P.M65979

@[expose] public section

namespace w387988

open NumberField IsDedekindDomain Module Polynomial w351061

section Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]


private theorem w113710 : Real.log |(discr L : ℝ)| =
    Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) +
      finrank F L * Real.log |(discr F : ℝ)| := by
  have h := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hD : Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) ≠ 0 := by
    intro h0
    have : (discr L).natAbs = 0 := by rw [h, h0, zero_mul]
    exact discr_ne_zero L (Int.natAbs_eq_zero.mp this)
  have hR : ((discr L).natAbs : ℝ) = (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) *
      ((discr F).natAbs : ℝ) ^ finrank F L := by exact_mod_cast h
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at hR
  rw [hR, Real.log_mul (by exact_mod_cast hD) (pow_ne_zero _ (by simpa using discr_ne_zero F)),
    Real.log_pow]

private theorem w581094 {x : L} (hx : x ≠ 0) :
    Real.log |(Algebra.norm ℚ x : ℝ)| ≤ Height.logHeight₁ x := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, NumberField.logHeight₁_eq,
    Real.log_prod (fun w _ => pow_ne_zero _ ((_root_.map_ne_zero _).mpr hx))]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace L, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun w _ => ?_) hfin
  rw [Real.log_pow, Real.posLog_apply]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)

private theorem w020280 {K : Type} [Field K] [NumberField K] {x : K}
    (hx : IsIntegral ℤ x) : ∑ᶠ v : FinitePlace K, Real.posLog (v x) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun v => (Real.posLog_eq_zero_iff _).mpr ?_
  let y : 𝓞 K := ⟨x, hx⟩
  rw [abs_of_nonneg (apply_nonneg v x), ← FinitePlace.norm_embedding_eq v x]
  exact FinitePlace.norm_le_one K v.maximalIdeal y

private theorem w035429 {K : Type} [Field K] [NumberField K] (σ : K ≃ₐ[ℚ] K) {x : K}
    (hx : IsIntegral ℤ x) : Height.logHeight₁ (σ x) = Height.logHeight₁ x := by
  have w507174 : IsIntegral ℤ (σ x) := hx.map ((σ : K →ₐ[ℚ] K).restrictScalars ℤ)
  rw [NumberField.logHeight₁_eq, NumberField.logHeight₁_eq, w020280 hx,
    w020280 w507174]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm σ.symm)
    (fun w : InfinitePlace K => (w.mult : ℝ) * Real.posLog (w x)))
  refine Finset.sum_congr rfl fun w _ => ?_
  have hm : (σ.symm • w).mult = w.mult := by
    have h := InfinitePlace.isReal_smul_iff (σ := σ.symm) (w := w)
    simp only [InfinitePlace.mult]
    split_ifs <;> simp_all
  simp [MulAction.toPerm, hm]

private theorem w086108 {K : Type} [Field K] [NumberField K] (s : Multiset K) :
    ht s.prod ≤ (s.map ht).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (w748277 _ _).trans (by linarith)

private theorem w964382 {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K]
    [Algebra L K] [Normal ℚ K] {p : L[X]} (hp : p.Monic) {θ : L} (hθ : IsIntegral ℤ θ)
    (w432456 : p.eval θ = 0) (hdvd : p ∣ (minpoly ℚ θ).map (algebraMap ℚ L)) :
    ht ((derivative p).eval θ) ≤ ((p.natDegree - 1 : ℕ) : ℝ) * (2 * ht θ + Real.log 2) := by
  classical
  set ι := algebraMap L K
  set q := p.map ι
  have w000881 : ι ((derivative p).eval θ) = (derivative q).eval (ι θ) := by
    rw [derivative_map, eval_map, eval₂_at_apply]
  have w803201 : minpoly ℚ (ι θ) = minpoly ℚ θ := minpoly.algebraMap_eq ι.injective θ
  have w145591 : IsIntegral ℤ (ι θ) := hθ.map (IsScalarTower.toAlgHom ℤ L K)
  have w619423 : ((minpoly ℚ (ι θ)).map (algebraMap ℚ K)).Splits := Normal.splits ‹_› (ι θ)
  have hqdvd : q ∣ (minpoly ℚ (ι θ)).map (algebraMap ℚ K) := by
    rw [w803201, IsScalarTower.algebraMap_eq ℚ L K, ← Polynomial.map_map]
    exact Polynomial.map_dvd ι hdvd
  have w190203 : q ≠ 0 := (hp.map ι).ne_zero
  have hsplit : q.Splits :=
    Splits.of_dvd w619423 (Polynomial.map_ne_zero (minpoly.ne_zero (w145591.tower_top (A := ℚ)))) hqdvd
  have hmem : ι θ ∈ q.roots := by
    rw [mem_roots w190203, IsRoot, eval_map, eval₂_at_apply, w432456, map_zero]
  have hconj : ∀ a ∈ q.roots, ht a = ht θ := by
    intro a ha
    have ha0 : q.eval a = 0 := (mem_roots w190203).mp ha
    have w372025 : aeval a (minpoly ℚ (ι θ)) = 0 := by
      rw [← eval_map_algebraMap]
      exact eval_eq_zero_of_dvd_of_eval_eq_zero hqdvd ha0
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (ι θ)) w372025
    have w634888 : σ.symm (ι θ) = a := by rw [← hσ, AlgEquiv.symm_apply_apply]
    rw [← w428660 (L := K) θ, ← w634888]
    simp only [ht]
    rw [w035429 σ.symm w145591]
  rw [← w428660 (L := K), w000881, hsplit.eval_root_derivative (hp.map ι) hmem]
  refine (w086108 _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ (2 * ht θ + Real.log 2) fun x hx => ?_).trans ?_
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    have ha' := Multiset.mem_of_mem_erase ha
    simp only [Function.comp_apply]
    refine (w727055 _ _).trans ?_
    rw [hconj a ha', w428660]
    linarith
  · rw [Multiset.card_map, Multiset.card_erase_of_mem hmem, ← hsplit.natDegree_eq_card_roots,
      natDegree_map, nsmul_eq_mul, Nat.pred_eq_sub_one]

private theorem w035952 {K : Type} [Field K] [NumberField K] (x : K) :
    Height.logHeight₁ x = finrank ℚ K * ht x := by
  have h : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

private theorem w458617 {θ : L} (hθ : IsIntegral ℤ θ)
    (hgen : IntermediateField.adjoin F {θ} = ⊤) :
    Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) ≤
      finrank ℚ L * (((finrank F L - 1 : ℕ) : ℝ) * (2 * ht θ + Real.log 2)) := by
  let w930615 : 𝓞 L := ⟨θ, hθ⟩
  have w826614 : IsIntegral F θ := Algebra.IsIntegral.isIntegral θ
  have hA : Algebra.adjoin F {algebraMap (𝓞 L) L w930615} = ⊤ := by
    change Algebra.adjoin F {θ} = ⊤
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w826614.isAlgebraic, hgen,
      IntermediateField.top_toSubalgebra]
  have hmem := aeval_derivative_mem_differentIdeal (𝓞 F) F L w930615 hA
  set y₀ := aeval w930615 (derivative (minpoly (𝓞 F) w930615))
  have hθ₀ : IsIntegral (𝓞 F) w930615 := Algebra.IsIntegral.isIntegral w930615
  have w159613 : minpoly F θ = (minpoly (𝓞 F) w930615).map (algebraMap (𝓞 F) F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions F L hθ₀
  set p := (minpoly F θ).map (algebraMap F L)
  have hy : algebraMap (𝓞 L) L y₀ = (derivative p).eval θ := by
    rw [derivative_map, eval_map_algebraMap, w159613, derivative_map, aeval_map_algebraMap,
      ← aeval_algebraMap_apply]
    rfl
  have hy0 : (derivative p).eval θ ≠ 0 := by
    rw [derivative_map, eval_map_algebraMap]
    exact Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable F θ)
      (minpoly.aeval F θ)
  have hy₀ : y₀ ≠ 0 := by
    intro h
    apply hy0
    rw [← hy, h, map_zero]
  have hN : Algebra.norm ℤ y₀ ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy₀
  have hle : Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) ≤ (Algebra.norm ℤ y₀).natAbs := by
    rw [← Ideal.absNorm_span_singleton]
    exact Nat.le_of_dvd (by rw [Ideal.absNorm_span_singleton]; exact Int.natAbs_pos.mpr hN)
      (Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem))
  have hD : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero fun h0 => by
      have := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
      rw [h0, zero_mul] at this
      exact discr_ne_zero L (Int.natAbs_eq_zero.mp this)
  have hcast : ((Algebra.norm ℤ y₀).natAbs : ℝ) = |(Algebra.norm ℚ ((derivative p).eval θ) : ℝ)| := by
    rw [← hy, ← Algebra.coe_norm_int, Nat.cast_natAbs, Rat.cast_intCast, Int.cast_abs]
  have w795580 : p.natDegree = finrank F L := by
    rw [natDegree_map, ← IntermediateField.adjoin.finrank w826614, hgen, IntermediateField.finrank_top']
  have hdvd : p ∣ (minpoly ℚ θ).map (algebraMap ℚ L) := by
    rw [IsScalarTower.algebraMap_eq ℚ F L, ← Polynomial.map_map]
    refine Polynomial.map_dvd _ (minpoly.dvd F θ ?_)
    rw [aeval_map_algebraMap, minpoly.aeval]
  have w432456 : p.eval θ = 0 := by rw [eval_map_algebraMap, minpoly.aeval]
  have : IsAlgClosure ℚ (AlgebraicClosure L) :=
    ⟨AlgebraicClosure.isAlgClosed L, Algebra.IsAlgebraic.trans ℚ L (AlgebraicClosure L)⟩
  let K := IntermediateField.normalClosure ℚ L (AlgebraicClosure L)
  have : NumberField K := ⟨⟩
  have w774704 := w964382 (K := K) ((minpoly.monic w826614).map (algebraMap F L)) hθ w432456 hdvd
  rw [w795580] at w774704
  calc Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ)
      ≤ Real.log |(Algebra.norm ℚ ((derivative p).eval θ) : ℝ)| := by
        rw [← hcast]
        exact Real.log_le_log (by exact_mod_cast hD) (by exact_mod_cast hle)
    _ ≤ Height.logHeight₁ ((derivative p).eval θ) := w581094 hy0
    _ = finrank ℚ L * ht ((derivative p).eval θ) := w035952 _
    _ ≤ _ := mul_le_mul_of_nonneg_left w774704 (Nat.cast_nonneg _)

end Helpers

theorem w887091 : w926456 := by
  intro F L _ _ _ _ _ ρ hρ
  obtain ⟨q, w190203, w890949, w937022⟩ := NumberField.exists_nat_le_mulHeight₁ ρ
  have hgen : IntermediateField.adjoin F {(q : L) * ρ} = ⊤ := by
    rw [eq_top_iff, ← hρ, IntermediateField.adjoin_simple_le_iff]
    have hq : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr w190203
    have hmem : (q : L)⁻¹ * ((q : L) * ρ) ∈ IntermediateField.adjoin F {(q : L) * ρ} :=
      mul_mem (inv_mem (IntermediateField.natCast_mem _ q))
        (IntermediateField.mem_adjoin_simple_self F _)
    rwa [← mul_assoc, inv_mul_cancel₀ hq, one_mul] at hmem
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w190203
  have w142431 : Real.log q ≤ finrank ℚ L * ht ρ := by
    rw [← w035952, Height.logHeight₁_eq_log_mulHeight₁]
    exact Real.log_le_log (by linarith) w890949
  have w328321 : ht ((q : L)) = Real.log q := by
    have := w602686 (F := L) (q : ℤ)
    rw [Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _),
      max_eq_left w094685] at this
    exact this
  have hθ : ht ((q : L) * ρ) ≤ (finrank ℚ L + 1) * ht ρ := by
    have := w748277 (q : L) ρ
    rw [w328321] at this
    linarith
  rw [w113710 (F := F)]
  have hE := w458617 w937022 hgen
  have hN : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    rw [← Module.finrank_mul_finrank ℚ F L, Nat.cast_mul]
  have hm1 : ((finrank F L - 1 : ℕ) : ℝ) ≤ finrank F L := by exact_mod_cast Nat.sub_le _ _
  have hh : 0 ≤ ht ρ := w552000 ρ
  have w304518 : 0 ≤ ht ((q : L) * ρ) := w552000 _
  have w667311 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have w437485 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ)
  set m : ℝ := ((finrank F L : ℕ) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  rw [hN] at hE hθ
  have hX : 2 * ht ((q : L) * ρ) + Real.log 2 ≤ 2 * (d * m + 1) * ht ρ + 1 := by linarith
  have key : d * m * (((finrank F L - 1 : ℕ) : ℝ) * (2 * ht ((q : L) * ρ) + Real.log 2)) ≤
      2 * d * m ^ 2 * ((d * m + 1) * ht ρ + 1) := by
    calc d * m * (((finrank F L - 1 : ℕ) : ℝ) * (2 * ht ((q : L) * ρ) + Real.log 2))
        ≤ d * m * (m * (2 * (d * m + 1) * ht ρ + 1)) := by gcongr
      _ ≤ 2 * d * m ^ 2 * ((d * m + 1) * ht ρ + 1) := by
        have : 0 ≤ d * m * m * ((d * m + 1) * ht ρ) := by positivity
        nlinarith
  linarith

end w387988
