module
public import P.M49703

@[expose] public section

namespace w387988.w688967

open w351061 IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

theorem w761383 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : w698702 w (a * b) = w698702 w a + w698702 w b := by
  unfold w698702
  rw [map_mul, WithZero.log_mul (by simpa using ha) (by simpa using hb)]
  ring

theorem w914261 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {a b : L}
    (ha : a ≠ 0) (hb : b ≠ 0) : w698702 w (a / b) = w698702 w a - w698702 w b := by
  unfold w698702
  rw [map_div₀, WithZero.log_div (by simpa using ha) (by simpa using hb)]
  ring

theorem w200908 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (a : L)
    (n : ℕ) : w698702 w (a ^ n) = n * w698702 w a := by
  unfold w698702
  rw [map_pow, WithZero.log_pow]
  simp

theorem w062878 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) {a : L}
    (ha : w.valuation L a ≤ 1) : 0 ≤ w698702 w a := by
  unfold w698702
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have h0 : w.valuation L a ≠ 0 := by simpa using ha0
  have := (WithZero.log_le_log h0 one_ne_zero).2 ha
  simp at this
  omega

theorem w959304 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {a : L} (ha : 0 ≤ w698702 w a) : w.valuation L a ≤ 1 := by
  unfold w698702 at ha
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have h0 : w.valuation L a ≠ 0 := by simpa using ha0
  rw [← WithZero.log_le_log h0 one_ne_zero]
  simp
  omega

theorem w431697 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  have : (n : L) = algebraMap (𝓞 L) L (n : 𝓞 L) := by simp
  rw [this]
  exact w.valuation_le_one _

omit [NumberField F] in
theorem w915331 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    w420111 W - 1728 = W.c₆ ^ 2 / W.Δ := by
  unfold w420111
  have := W.c_relation
  field_simp
  linear_combination -this

theorem w473711 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (w148024 : W.c₄ ≠ 0)
    (w833170 : W.c₆ ≠ 0) (e : ℕ) (he : e = 2 ∨ e = 3) (v : HeightOneSpectrum (𝓞 F))
    (hj : 0 ≤ w698702 v (w420111 W)) (hd : ¬ (e : ℤ) ∣ w698702 v W.Δ) :
    1 ≤ w698702 v (w420111 W * (w420111 W - 1728)) := by
  have hj0 : w420111 W ≠ 0 := by unfold w420111; exact div_ne_zero (pow_ne_zero _ w148024) hΔ
  have hj1 : w420111 W - 1728 ≠ 0 := by
    rw [w915331 W hΔ]; exact div_ne_zero (pow_ne_zero _ w833170) hΔ
  have hj' : 0 ≤ w698702 v (w420111 W - 1728) := by
    apply w062878
    refine le_trans (Valuation.map_sub _ _ _) (max_le (w959304 v hj) ?_)
    exact_mod_cast w431697 v 1728
  rw [w761383 v hj0 hj1]
  have e1 : w698702 v (w420111 W) = 3 * w698702 v W.c₄ - w698702 v W.Δ := by
    unfold w420111; rw [w914261 v (pow_ne_zero _ w148024) hΔ, w200908]; push_cast; ring
  have e2 : w698702 v (w420111 W - 1728) = 2 * w698702 v W.c₆ - w698702 v W.Δ := by
    rw [w915331 W hΔ, w914261 v (pow_ne_zero _ w833170) hΔ, w200908]; push_cast; ring
  rcases he with rfl | rfl
  · have : w698702 v (w420111 W - 1728) ≠ 0 := by
      intro h0; apply hd; rw [e2] at h0; exact ⟨w698702 v W.c₆, by push_cast; linarith⟩
    omega
  · have : w698702 v (w420111 W) ≠ 0 := by
      intro h0; apply hd; rw [e1] at h0; exact ⟨w698702 v W.c₄, by push_cast; linarith⟩
    omega

omit [NumberField F] in
theorem w278680 {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (W : WeierstrassCurve F) (f : K →ₐ[F] L) (P : (W.baseChange K).toAffine.Point) (i : Fin 2) :
    (Affine.Point.map (W' := W) f P).xRep i = f (P.xRep i) := by
  cases P <;> fin_cases i <;> simp [Affine.Point.map, Affine.Point.xRep]

theorem w717745 (W : WeierstrassCurve F) (K : IntermediateField F (AlgebraicClosure F))
    [DecidableEq K] (σ : K ≃ₐ[F] K) (n : ℕ) (P : (W.baseChange K).toAffine.Point) :
    w465311 W (σ.liftNormal (AlgebraicClosure F) ^ n) (Affine.Point.map (W' := W) K.val P) =
      Affine.Point.map (W' := W) K.val
        (Affine.Point.map (W' := W) ((σ ^ n : K ≃ₐ[F] K) : K →ₐ[F] K) P) := by
  have key : ((σ.liftNormal (AlgebraicClosure F) ^ n :
      AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp K.val =
        K.val.comp ((σ ^ n : K ≃ₐ[F] K) : K →ₐ[F] K) := by
    induction n with
    | zero => ext x; simp
    | succ n ih =>
      ext x
      have h1 : (σ.liftNormal (AlgebraicClosure F)) (K.val x) = K.val (σ x) :=
        AlgEquiv.liftNormal_commutes σ (AlgebraicClosure F) x
      have h2 := DFunLike.congr_fun ih (σ x)
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h2 ⊢
      rw [pow_succ, AlgEquiv.mul_apply, h1, h2, pow_succ, AlgEquiv.mul_apply]
  unfold w465311
  rw [Affine.Point.map_map, Affine.Point.map_map, key]

noncomputable def w445631 {K : Type} [Field K] [Algebra F K] (W : WeierstrassCurve F) :
    (W.baseChange K).toAffine.Point → Finset K
  | .zero => ∅
  | .some (x := x) (y := y) _ => {x, y}

theorem w945790 (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ w316265 W) (he : w900482 W p e) :
    ∃ K : IntermediateField F (AlgebraicClosure F), FiniteDimensional F K ∧ IsGalois F K ∧
      (∃ ξ : K, IsPrimitiveRoot ξ 12) ∧
      ∀ [DecidableEq K] (R : w316265 W), p • R = 0 →
        ∃ R' : (W.baseChange K).toAffine.Point, Affine.Point.map (W' := W) K.val R' = R := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) 12
  let S : Set (AlgebraicClosure F) :=
    ↑(insert ζ (Finset.univ.biUnion fun v => w445631 W (e v)))
  let K₀ := IntermediateField.adjoin F S
  have hK₀ : FiniteDimensional F K₀ :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let K := IntermediateField.normalClosure F K₀ (AlgebraicClosure F)
  have hle : K₀ ≤ K := IntermediateField.le_normalClosure K₀
  have hS : ∀ x ∈ S, x ∈ K := fun x hx => hle (IntermediateField.subset_adjoin F S hx)
  have w375782 : ζ ∈ K := hS ζ (by simp [S])
  refine ⟨K, inferInstance, inferInstance, ⟨⟨ζ, w375782⟩, ?_⟩, ?_⟩
  · exact (IsPrimitiveRoot.map_iff_of_injective (f := K.val) K.val.injective).mp hζ
  · intro _ R hR
    obtain ⟨v, rfl⟩ := he.2 R hR
    have hmem : ∀ z ∈ w445631 W (e v), z ∈ K := fun z hz =>
      hS z (by
        simp only [S, Finset.coe_insert, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
          Set.iUnion_true, Set.mem_insert_iff, Set.mem_iUnion, Finset.mem_coe]
        exact Or.inr ⟨v, hz⟩)
    revert hmem
    rcases e v with _ | ⟨x, y, hxy⟩
    · intro _
      exact ⟨0, rfl⟩
    · intro hmem
      have hx : x ∈ K := hmem x (by simp [w445631])
      have hy : y ∈ K := hmem y (by simp [w445631])
      have hns : (W.baseChange K).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ :=
        (W.toAffine.baseChange_nonsingular (f := K.val) K.val.injective
          ⟨x, hx⟩ ⟨y, hy⟩).mp hxy
      exact ⟨Affine.Point.some _ _ hns, rfl⟩

theorem w380841 {L : Type} [Field L] [NumberField L] {a : L}
    (ha : a ≠ 0) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 L)), ∀ w, w.valuation L a ≠ 1 → w ∈ S := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) a
  have hn : n ≠ 0 := by rintro rfl; simp at ha
  have w579870 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hfin := Ideal.finite_factors (R := 𝓞 L) (I := Ideal.span {n * d})
    (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hn w579870)
  refine ⟨hfin.toFinset, fun w hw => hfin.mem_toFinset.2 ?_⟩
  rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
  by_contra hnot
  apply hw
  have h1 : n ∉ w.asIdeal := fun h => hnot (w.asIdeal.mul_mem_right d h)
  have h2 : d ∉ w.asIdeal := fun h => hnot (w.asIdeal.mul_mem_left n h)
  have e1 : w.intValuation n = 1 := le_antisymm (w.intValuation_le_one n)
    (not_lt.1 fun h => h1 ((w.intValuation_lt_one_iff_mem n).1 h))
  have e2 : w.intValuation d = 1 := le_antisymm (w.intValuation_le_one d)
    (not_lt.1 fun h => h2 ((w.intValuation_lt_one_iff_mem d).1 h))
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, e1, e2, div_one]

theorem w540191 {L : Type} [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.LiesOver v.asIdeal) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : F, w.valuation L (algebraMap F L x) = v.valuation F x ^ n :=
  have := hw
  ⟨v.asIdeal.ramificationIdx' w.asIdeal,
    Nat.pos_of_ne_zero
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal v.ne_bot),
    fun x => (HeightOneSpectrum.valuation_liesOver L v w x).symm⟩

theorem w276656 {L : Type} [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) (hx : 1 ≤ w698702 v x)
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ w, w.asIdeal.LiesOver v.asIdeal → w ∈ S) :
    (finrank F L : ℝ) * log (Ideal.absNorm v.asIdeal) ≤ ∑ w ∈ S,
      (if w.asIdeal.LiesOver v.asIdeal then (w698702 w (algebraMap F L x) : ℝ) *
        log (Ideal.absNorm w.asIdeal) else 0) := by
  have w165435 : 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := Real.log_natCast_nonneg _
  have w220495 : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal →
      ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) *
        log (Ideal.absNorm v.asIdeal) ≤
      (w698702 w (algebraMap F L x) : ℝ) * log (Ideal.absNorm w.asIdeal) := by
    intro w hw
    have w472461 : w698702 w (algebraMap F L x) =
        (w.asIdeal.ramificationIdx (𝓞 F) : ℤ) * w698702 v x := by
      unfold w698702
      rw [← HeightOneSpectrum.valuation_liesOver L v w x, WithZero.log_pow,
        Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, nsmul_eq_mul]
      ring
    have hnorm : (Ideal.absNorm w.asIdeal : ℝ) =
        (Ideal.absNorm v.asIdeal : ℝ) ^ w.asIdeal.inertiaDeg (𝓞 F) := by
      rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal]
      push_cast
      rfl
    rw [w472461, hnorm, Real.log_pow]
    push_cast
    have h1 : (1 : ℝ) ≤ w698702 v x := by exact_mod_cast hx
    have he : (0 : ℝ) ≤ w.asIdeal.ramificationIdx (𝓞 F) := by positivity
    have hf : (0 : ℝ) ≤ w.asIdeal.inertiaDeg (𝓞 F) := by positivity
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg he hf) w165435) (sub_nonneg.2 h1)]
  have hsum : ∑ w ∈ S.filter (fun w => w.asIdeal.LiesOver v.asIdeal),
      w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = finrank F L := by
    rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L,
      ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)]
    refine Finset.sum_bij (fun w hw => (⟨w.asIdeal, w.isPrime, (Finset.mem_filter.mp hw).2⟩ :
      v.asIdeal.primesOver (𝓞 L))) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ h
      exact HeightOneSpectrum.ext (congrArg Subtype.val h)
    · intro q _
      have hq : q.1.LiesOver v.asIdeal := q.2.2
      have w190203 : q.1 ≠ ⊥ := by
        intro h0
        apply v.ne_bot
        rw [hq.over, h0]
        exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
      let w : HeightOneSpectrum (𝓞 L) := ⟨q.1, q.2.1, w190203⟩
      exact ⟨w, Finset.mem_filter.mpr ⟨hS w hq, hq⟩, rfl⟩
  calc (finrank F L : ℝ) * log (Ideal.absNorm v.asIdeal)
      = ∑ w ∈ S, (if w.asIdeal.LiesOver v.asIdeal then
          ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) *
            log (Ideal.absNorm v.asIdeal) else 0) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul, ← hsum]
        push_cast
        rfl
    _ ≤ _ := by
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs with hw
        · exact w220495 w hw
        · exact le_rfl

def w461189 (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem w728765 (k : ℕ) (hk : 2 ≤ k) : 5 ≤ w461189 k :=
  calc 5 ≤ 2 ^ 2 ^ 2 := by norm_num
    _ ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)

theorem w861076 : w336002 = w461189 160 := rfl

theorem w402458 : 5 ≤ w336002 :=
  (w728765 160 (by norm_num)).trans w861076.ge

theorem w414622 (w703352 : w293809) (w636541 : w950417)
    (hIn : w878901) (W : WeierstrassCurve F) (p e : ℕ) (s : Finset (w316265 W))
    (hΔ : W.Δ ≠ 0) (w148024 : W.c₄ ≠ 0) (w833170 : W.c₆ ≠ 0) (hp : p.Prime)
    (hpT : w336002 ≤ p)
    (he : e = 2 ∨ e = 3) (hs : ∀ T ∈ s, addOrderOf T = p)
    (w706694 : ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (∀ R : w316265 W, p • R = 0 → (w465311 W (τ ^ e) R).xRep = R.xRep) →
      (∃ R : w316265 W, p • R = 0 ∧ (w465311 W τ R).xRep ≠ R.xRep) →
        ∃ T ∈ s, w465311 W τ T ∈ AddSubgroup.zmultiples T) :
    ht (w420111 W) ≤ log p ^ 3 ∨
      w299201 W p e ≤ s.card * (ht (w420111 W) / 5000 + log p ^ 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have w729210 : 5 ≤ p := le_trans w402458 hpT
  by_cases w740289 : ht (w420111 W) ≤ log p ^ 3
  · exact Or.inl w740289
  right
  obtain ⟨e0, he0, -⟩ := w703352 F W p hΔ (by omega)
  obtain ⟨K, w539050, w734005, ⟨ξ, hξ⟩, w596460⟩ := w945790 W p e0 he0
  let _ : DecidableEq K := fun a b => Classical.propDecidable (a = b)
  have hdesc : ∀ R : w316265 W, p • R = 0 → ∃ R' : (W.baseChange K).toAffine.Point,
      Affine.Point.map (W' := W) K.val R' = R := fun R hR => w596460 R hR
  let _ : NumberField K :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F K }
  have hinj : Function.Injective (Affine.Point.map (W' := W) K.val) :=
    Affine.Point.map_injective K.val
  obtain ⟨S0, hS0⟩ : ∃ S0 : (W.baseChange K).toAffine.Point, addOrderOf S0 = p := by
    have w573381 : (Pi.single 0 1 : Fin 2 → ZMod p) ≠ 0 := by
      intro h; have := congr_fun h 0; simp at this
    have hT : p • e0 (Pi.single 0 1) = 0 := by
      rw [← map_nsmul]
      have : p • (Pi.single 0 1 : Fin 2 → ZMod p) = 0 := by ext i; simp
      rw [this, map_zero]
    obtain ⟨S0, hS0⟩ := hdesc _ hT
    refine ⟨S0, ?_⟩
    rw [← addOrderOf_injective _ hinj S0, hS0]
    exact addOrderOf_eq_prime hT fun h => w573381 (he0.1 (h.trans (map_zero e0).symm))
  have hd' : ∀ T : w316265 W, ∃ T' : (W.baseChange K).toAffine.Point,
      p • T = 0 → Affine.Point.map (W' := W) K.val T' = T := fun T => by
    by_cases h : p • T = 0
    · obtain ⟨T', hT'⟩ := hdesc T h; exact ⟨T', fun _ => hT'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose desc w329843 using hd'
  have w217862 : ∀ T ∈ s, p • T = 0 := fun T hT => by
    rw [← hs T hT]; exact addOrderOf_nsmul_eq_zero T
  set x : F := w420111 W * (w420111 W - 1728) with hx
  set a : HeightOneSpectrum (𝓞 K) → ℝ := fun w =>
    (w698702 w (algebraMap F K x) : ℝ) * log (Ideal.absNorm w.asIdeal) with ha
  obtain ⟨w914238, w833597⟩ := w380841 (L := K)
    (a := algebraMap F K W.Δ) (by simpa using hΔ)
  set S : w316265 W → Finset (HeightOneSpectrum (𝓞 K)) :=
    fun T => w914238.filter (w548279 W p (desc T)) with hS
  have hbound : ∀ T ∈ s,
      (∑ w ∈ S T, a w) / finrank ℚ K ≤ ht (w420111 W) / 5000 + log p ^ 3 := by
    intro T hT
    have h1 : addOrderOf (desc T) = p := by
      rw [← addOrderOf_injective _ hinj, w329843 T (w217862 T hT), hs T hT]
    rcases w636541 F K W p (desc T) (S T) ξ hΔ hp hpT hξ h1
      (fun w hw => (Finset.mem_filter.1 hw).2) with h | h
    · exact absurd h w740289
    · exact h
  have w837253 : ∀ {L : Type} [Field L] [NumberField L] [Algebra F L]
      (w : HeightOneSpectrum (𝓞 L)),
      w.valuation L (algebraMap F L (w420111 W)) ≤ 1 → 0 ≤ w698702 w (algebraMap F L x) := by
    intro L _ _ _ w hw
    apply w062878
    rw [hx, map_mul, map_mul]
    refine mul_le_one' hw ?_
    rw [map_sub, map_ofNat]
    refine le_trans (Valuation.map_sub _ _ _) (max_le hw ?_)
    exact_mod_cast w431697 w 1728
  have ha0 : ∀ T, ∀ w ∈ S T, 0 ≤ a w := by
    intro T w hw
    have w691869 := (Finset.mem_filter.1 hw).2
    exact mul_nonneg (by exact_mod_cast w837253 w w691869.2.1) (Real.log_natCast_nonneg _)
  set V : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F (6 * p : F) = 1 ∧
    0 ≤ w698702 v (w420111 W) ∧ ¬ (e : ℤ) ∣ w698702 v W.Δ} with hV
  obtain ⟨w385731, w072954⟩ := w380841 (a := W.Δ) hΔ
  have w359748 : V.Finite := by
    refine (w385731.finite_toSet).subset fun v w573381 => w072954 v fun h1 => w573381.2.2 ?_
    unfold w698702; rw [h1]; simp
  have w833760 : ∀ v ∈ V, ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver v.asIdeal →
      ∃ T ∈ s, w548279 W p (desc T) w := by
    intro v w573381 w hw
    obtain ⟨n, hn, w107972⟩ := w540191 v w hw
    obtain ⟨σ, w097013, w399197, w462571⟩ :=
      hIn F K W p e S0 v w hΔ hp w729210 he hS0 hw w573381.1 w573381.2.1 w573381.2.2
    set τ := σ.liftNormal (AlgebraicClosure F)
    have hA : ∀ R : w316265 W, p • R = 0 → (w465311 W (τ ^ e) R).xRep = R.xRep := by
      intro R hR
      obtain ⟨R', hR'⟩ := hdesc R hR
      have w011898 : p • R' = 0 := hinj (by rw [map_nsmul, hR', hR, map_zero])
      rw [← hR', w717745 W K σ e R']
      funext i
      rw [w278680 (f := K.val)
          (P := Affine.Point.map (W' := W) ((σ ^ e : K ≃ₐ[F] K) : K →ₐ[F] K) R'),
        w278680 (f := K.val) (P := R'), w462571 R' w011898]
    have hB' : ∃ R : w316265 W, p • R = 0 ∧ (w465311 W τ R).xRep ≠ R.xRep := by
      refine ⟨Affine.Point.map (W' := W) K.val S0, ?_, ?_⟩
      · rw [← map_nsmul, ← hS0, addOrderOf_nsmul_eq_zero, map_zero]
      · have h1 := w717745 W K σ 1 S0
        rw [pow_one, pow_one] at h1
        rw [h1]
        intro hcontra
        apply w399197
        funext i
        have := congr_fun hcontra i
        rw [w278680 (f := K.val) (P := Affine.Point.map (W' := W) (σ : K →ₐ[F] K) S0),
          w278680 (f := K.val) (P := S0)] at this
        exact K.val.injective this
    obtain ⟨T, hT, w951511⟩ := w706694 τ hA hB'
    refine ⟨T, hT, ?_, ?_, σ, w097013, ?_, S0, ?_, w399197⟩
    · have := w107972 (6 * p : F)
      rw [w573381.1, one_pow, map_mul, map_ofNat, map_natCast] at this
      exact this
    · have := w107972 (W.c₄ ^ 3 / W.Δ)
      rw [this]
      exact pow_le_one' (w959304 v w573381.2.1) n
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 w951511
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, hinj ?_⟩
      have h1 := w717745 W K σ 1 (desc T)
      rw [pow_one, pow_one, w329843 T (w217862 T hT)] at h1
      rw [map_zsmul, w329843 T (w217862 T hT), hk, h1]
    · rw [← hS0]; exact addOrderOf_nsmul_eq_zero S0
  set w117315 := w359748.toFinset with hVs
  have w424931 : ∀ v ∈ w117315, (finrank F K : ℝ) * log (Ideal.absNorm v.asIdeal) ≤
      ∑ w ∈ w914238, (if w.asIdeal.LiesOver v.asIdeal then
        ∑ T ∈ s, (if w548279 W p (desc T) w then a w else 0) else 0) := by
    intro v hvs
    have w573381 : v ∈ V := w359748.mem_toFinset.1 hvs
    have hW : ∀ w : HeightOneSpectrum (𝓞 K), w.asIdeal.LiesOver v.asIdeal → w ∈ w914238 := by
      intro w hw
      apply w833597
      obtain ⟨n, hn, w107972⟩ := w540191 v w hw
      rw [w107972]
      intro h1
      have w713276 : v.valuation F W.Δ ≠ 1 := by
        intro h; apply w573381.2.2; unfold w698702; rw [h]; simp
      have w183632 : v.valuation F W.Δ ≠ 0 := by simpa using hΔ
      apply w713276
      have := congrArg WithZero.log h1
      rw [WithZero.log_pow, WithZero.log_one, nsmul_eq_mul] at this
      have h2 : WithZero.log (v.valuation F W.Δ) = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (by exact_mod_cast h) hn.ne'
        · exact h
      rw [← WithZero.exp_log w183632, h2, WithZero.exp_zero]
    refine le_trans (w276656 v x
      (w473711 W hΔ w148024 w833170 e he v w573381.2.1 w573381.2.2) w914238 hW) ?_
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with hw
    · obtain ⟨T, hT, w553500⟩ := w833760 v w573381 w hw
      have w738511 : w ∈ S T := Finset.mem_filter.2 ⟨hW w hw, w553500⟩
      have hle : (if w548279 W p (desc T) w then a w else 0) ≤
          ∑ T' ∈ s, (if w548279 W p (desc T') w then a w else 0) :=
        Finset.single_le_sum (f := fun T' => if w548279 W p (desc T') w then a w else 0)
          (fun T' _ => by
            split_ifs with h'
            · exact ha0 T' w (Finset.mem_filter.2 ⟨hW w hw, h'⟩)
            · exact le_rfl) hT
      simpa [w553500] using hle
    · exact le_rfl
  set B : HeightOneSpectrum (𝓞 K) → ℝ :=
    fun w => ∑ T ∈ s, (if w548279 W p (desc T) w then a w else 0) with hB
  have hB0 : ∀ w, 0 ≤ B w := fun w => Finset.sum_nonneg fun T _ => by
    split_ifs with h'
    · exact mul_nonneg (by exact_mod_cast w837253 w h'.2.1) (Real.log_natCast_nonneg _)
    · exact le_rfl
  have hsum : (finrank F K : ℝ) * ∑ v ∈ w117315, log (Ideal.absNorm v.asIdeal) ≤
      ∑ T ∈ s, ∑ w ∈ S T, a w := by
    rw [Finset.mul_sum]
    calc ∑ v ∈ w117315, (finrank F K : ℝ) * log (Ideal.absNorm v.asIdeal)
        ≤ ∑ v ∈ w117315, ∑ w ∈ w914238, (if w.asIdeal.LiesOver v.asIdeal then B w else 0) :=
          Finset.sum_le_sum w424931
      _ = ∑ w ∈ w914238, ∑ v ∈ w117315, (if w.asIdeal.LiesOver v.asIdeal then B w else 0) :=
          Finset.sum_comm
      _ ≤ ∑ w ∈ w914238, B w := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : (w117315.filter fun v => w.asIdeal.LiesOver v.asIdeal).card ≤ 1 := by
            refine Finset.card_le_one.2 fun v1 h1 v2 h2 => ?_
            have e1 := (Finset.mem_filter.1 h1).2.over
            have e2 := (Finset.mem_filter.1 h2).2.over
            exact HeightOneSpectrum.ext (e1.trans e2.symm)
          calc ((w117315.filter fun v => w.asIdeal.LiesOver v.asIdeal).card : ℝ) * B w ≤ 1 * B w :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hB0 w)
            _ = B w := one_mul _
      _ = ∑ T ∈ s, ∑ w ∈ w914238, (if w548279 W p (desc T) w then a w else 0) :=
          Finset.sum_comm
      _ = ∑ T ∈ s, ∑ w ∈ S T, a w := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [hS, Finset.sum_filter]
  have w795580 : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w345919 : (0 : ℝ) < finrank F K := by exact_mod_cast Module.finrank_pos
  have hell : w299201 W p e =
      (∑ v ∈ w117315, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
    unfold w299201
    congr 1
    exact finsum_mem_eq_finite_toFinset_sum _ w359748
  rw [hell]
  calc (∑ v ∈ w117315, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F
      = ((finrank F K : ℝ) * ∑ v ∈ w117315, log (Ideal.absNorm v.asIdeal)) / finrank ℚ K := by
        rw [w795580]; field_simp
    _ ≤ (∑ T ∈ s, ∑ w ∈ S T, a w) / finrank ℚ K :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = ∑ T ∈ s, (∑ w ∈ S T, a w) / finrank ℚ K := by rw [Finset.sum_div]
    _ ≤ ∑ T ∈ s, (ht (w420111 W) / 5000 + log p ^ 3) := Finset.sum_le_sum hbound
    _ = s.card * (ht (w420111 W) / 5000 + log p ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]

end w387988.w688967
