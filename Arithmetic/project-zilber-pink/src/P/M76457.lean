import P.M30729
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w581521.w527224.w408519
open IntermediateField IsUltrametricDist
noncomputable section
variable {K C : Type} [Field K] [NormedField C] [IsUltrametricDist C] [Algebra K C] {p : ℕ}

section
variable {F : Type} [Field F] [Algebra F C] [IsAlgClosed C] [Algebra.IsAlgebraic F C] (E : IntermediateField F C)
omit [IsUltrametricDist C] in
theorem ext (σ : E →ₐ[F] C) : ∃ τ : C ≃ₐ[F] C, ∀ y : E, τ y = σ y :=
  haveI : IsAlgClosure F C := ⟨inferInstance, inferInstance⟩
  ⟨AlgEquiv.ofBijective (σ.liftNormal C) (AlgHom.normal_bijective F C C _), σ.liftNormal_commutes C⟩
variable [CharZero C] [FiniteDimensional F E]
omit [IsUltrametricDist C] in
theorem w225675 {y : C} (hy : y ∈ E) : ∃ (a : F) (s : Finset (E →ₐ[F] C)) (τ : (E →ₐ[F] C) → C ≃ₐ[F] C),
    s.card = Module.finrank F E ∧ algebraMap F C a = ∏ i ∈ s, τ i y := by
  haveI := RingHom.charZero (algebraMap F C)
  choose τ hτ using ext E
  exact ⟨_, Finset.univ, τ, AlgHom.card F E C, (Algebra.norm_eq_prod_embeddings F C (⟨y, hy⟩ : E)).trans
    (Finset.prod_congr rfl fun σ _ => (hτ σ ⟨y, hy⟩).symm)⟩
theorem v469795 (iso : ∀ (σ : C ≃ₐ[F] C) x, ‖σ x‖ = ‖x‖) (q0 : (p : C) ≠ 0) (w087246 : ‖(p : C)‖ < 1) {s : ℝ} (s1 : s < 1) :
    ∃ (n : ℕ) (e : Fin n → E), (∀ i, ‖(e i : C)‖ ≤ 1) ∧ Submodule.span F (Set.range e) = ⊤ ∧
      ∀ a : Fin n → F, ‖((∑ i, a i • e i : E) : C)‖ ≤ 1 → ∀ i, s * ‖algebraMap F C (a i)‖ ≤ 1 := by
  haveI := RingHom.charZero (algebraMap F C)
  let b := Module.finBasis F E
  let σ : Fin (Module.finrank F E) ≃ (E →ₐ[F] C) := (Fintype.equivFinOfCardEq (AlgHom.card F E C)).symm
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : (Fin (Module.finrank F E) → E) → C, ∀ e, Δ e = (Matrix.of fun i j => σ j (e i)).det := ⟨_, fun _ => rfl⟩
  have up : ∀ e (a : Fin (Module.finrank F E) → F) i, Δ (Function.update e i (∑ i, a i • e i)) = algebraMap F C (a i) * Δ e :=
    fun e a i => by
      rw [hΔ, hΔ, ← smul_eq_mul, ← Matrix.det_updateRow_sum _ i fun i => algebraMap F C (a i)]
      refine congrArg Matrix.det (Matrix.ext fun k j => ?_)
      by_cases c : k = i <;> simp [c, Algebra.smul_def, Matrix.updateRow_apply]
  have w236842 : BddAbove {t | ∃ e, (∀ i, ‖(e i : C)‖ ≤ 1) ∧ t = ‖Δ e‖} := ⟨1, by
    rintro _ ⟨e, he, rfl⟩
    rw [hΔ, Matrix.det_apply']
    refine sum_mem (S := v129527 C) fun π _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => ?_)
    obtain ⟨τ, hτ⟩ := ext E (σ i)
    exact ((congrArg norm (hτ _)).symm.trans (iso τ _)).trans_le (he _)⟩
  obtain ⟨e₀, h1, h2⟩ : ∃ e, (∀ i, ‖(e i : C)‖ ≤ 1) ∧ Δ e ≠ 0 := by
    choose k hk using fun i => exists_pow_lt_of_lt_one (by positivity : 0 < (‖(b i : C)‖ + 1)⁻¹) w087246
    refine ⟨fun i => p ^ k i * b i, fun i => ?_, ?_⟩
    · have := (lt_inv_mul_iff₀ (by positivity)).1 ((hk i).trans_eq (mul_one _).symm)
      push_cast
      rw [norm_mul, norm_pow]
      nlinarith [pow_nonneg (norm_nonneg (p : C)) (k i)]
    · have := (map_ne_zero (algebraMap F C)).2 (Algebra.discr_not_zero_of_basis F b)
      rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F C b σ] at this
      simp only [hΔ, map_mul, map_pow, map_natCast]
      exact (Matrix.det_mul_column (fun i => (p : C) ^ k i) (Matrix.of fun i j => σ j (b i))).trans_ne (mul_ne_zero
        (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ q0) fun z => this (pow_eq_zero_of_le one_le_two ((pow_one _).trans z)))
  have m0 : ‖Δ e₀‖ ∈ {t | ∃ e, (∀ i, ‖(e i : C)‖ ≤ 1) ∧ t = ‖Δ e‖} := ⟨e₀, h1, rfl⟩
  have S0 := (norm_pos_iff.2 h2).trans_le (le_csSup w236842 m0)
  obtain ⟨_, ⟨e, he, rfl⟩, lt⟩ := exists_lt_of_lt_csSup (Set.nonempty_of_mem m0)
    (mul_lt_of_lt_one_left S0 (max_lt s1 one_pos : max s 0 < 1))
  have d0 : Δ e ≠ 0 := norm_pos_iff.1 ((mul_nonneg (le_max_right _ _) S0.le).trans_lt lt)
  refine ⟨_, e, he, (Fintype.linearIndependent_iff.2 fun a z i => ?_).span_eq_top_of_card_eq_finrank' (Fintype.card_fin _),
    fun a ha i => ?_⟩
  · have := (up e a i).symm.trans ((congrArg (fun t => Δ (Function.update e i t)) (z.trans (by simp))).trans (up e 0 i))
    exact (algebraMap F C).injective (mul_right_cancel₀ d0 this)
  · have := le_csSup w236842 ⟨Function.update e i (∑ i, a i • e i), fun j => by
      rw [Function.update_apply]; split_ifs; exacts [ha, he j], rfl⟩
    rw [up, norm_mul] at this
    refine le_of_mul_le_mul_right ?_ S0
    nlinarith [norm_nonneg (algebraMap F C (a i)), mul_le_mul_of_nonneg_right (le_max_left s 0) S0.le]
end

variable [CharZero C] [Algebra.IsAlgebraic K C] (B : Base K C p) (M : IntermediateField K C)
include B
omit [IsUltrametricDist C] in
theorem Base.w405995 [IsAlgClosed C] [FiniteDimensional K M] : ∃ π ∈ M, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧
    ∀ x ∈ M, x ≠ 0 → ‖x‖ ≤ 1 → ∃ n : ℕ, ‖x‖ = ‖π‖ ^ n := by
  classical
  have d0 := (Module.finrank_pos (R := K) (M := M)).ne'
  have ex : ∀ x ∈ M, 0 < ‖x‖ → ‖x‖ < 1 → ∃ n : ℕ, ‖x‖ ^ Module.finrank K M = ‖(p : C)‖ ^ n := fun x hx x0 x1 => by
    obtain ⟨a, s, τ, h1, h2⟩ := w225675 M hx
    have e : ‖algebraMap K C a‖ = ‖x‖ ^ Module.finrank K M := by simp only [h2, norm_prod, B.iso, Finset.prod_const, h1]
    obtain ⟨n, hn⟩ := B.w739387 a fun z => (pow_pos x0 _).ne (by rw [← e, z, map_zero, norm_zero])
    lift n to ℕ using (zpow_le_one_iff_right_of_lt_one₀ B.v585129 B.lt).1 ((hn.symm.trans e).trans_le (pow_le_one₀ x0.le x1.le))
    exact ⟨n, (e.symm.trans hn).trans (zpow_natCast _ _)⟩
  have h : ∃ n : ℕ, ∃ x ∈ M, 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖ ^ Module.finrank K M = ‖(p : C)‖ ^ n := ⟨_, p, M.natCast_mem p, B.v585129, B.lt, rfl⟩
  obtain ⟨π, m, a, b, c⟩ := Nat.find_spec h
  refine ⟨π, m, a, b, fun x hx x0 x1 => ?_⟩
  obtain ⟨n, n1, w570428⟩ := exists_nat_pow_near_of_lt_one (norm_pos_iff.2 x0) x1 a b
  refine ⟨n, w570428.eq_of_not_lt fun l => ?_⟩
  have w253539 : ‖π‖ < ‖x / π ^ n‖ := by rwa [norm_div, norm_pow, lt_div_iff₀ (pow_pos a n), ← pow_succ']
  have w223984 : ‖x / π ^ n‖ < 1 := by rwa [norm_div, norm_pow, div_lt_one (pow_pos a n)]
  have w258636 := div_mem hx (pow_mem m n)
  obtain ⟨k, hk⟩ := ex _ w258636 (a.trans w253539) w223984
  exact (pow_lt_pow_left₀ w253539 a.le d0).not_ge (hk.trans_le ((pow_le_pow_of_le_one B.v585129.le B.lt.le
    (Nat.find_min' h ⟨_, w258636, a.trans w253539, w223984, hk⟩)).trans_eq c.symm))
omit [CharZero C] in
theorem Base.v163401 {x : C} (hx : x ∈ M) (x1 : ‖x‖ ≤ 1) : ∃ u ∈ M, ‖u‖ ≤ 1 ∧ ‖x - u ^ p‖ < 1 := by
  haveI := Fact.mk B.prime
  obtain ⟨k, _, φ, hφ⟩ : ∃ (k : Type) (_ : Field k) (φ : v129527 C →+* k), ∀ y, φ y = 0 ↔ ‖(y : C)‖ < 1 := by
    let I : Ideal (v129527 C) := ⟨⟨⟨{y | ‖(y : C)‖ < 1}, fun a b => (norm_add_le_max _ _).trans_lt (max_lt a b)⟩,
      norm_zero.trans_lt one_pos⟩, fun c y h => (norm_mul (c : C) y).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right c.2
        (norm_nonneg _) h)⟩
    haveI : I.IsMaximal := Ideal.isMaximal_iff.2 ⟨norm_one.not_lt, fun J y _ h m => by
      have e : 1 ≤ ‖(y : C)‖ := not_lt.1 h
      exact (Subtype.ext (inv_mul_cancel₀ (norm_pos_iff.1 (one_pos.trans_le e))) :
        (⟨(y : C)⁻¹, (norm_inv _).trans_le (inv_le_one_of_one_le₀ e)⟩ : v129527 C) * y = 1) ▸ J.mul_mem_left _ m⟩
    exact ⟨_, Ideal.Quotient.field I, Ideal.Quotient.mk I, fun y => Ideal.Quotient.eq_zero_iff_mem⟩
  haveI : CharP k p := (CharP.charP_iff_prime_eq_zero B.prime).2 ((map_natCast φ p).symm.trans ((hφ _).2 B.lt))
  let r : IntermediateField K C → Subfield k := fun N =>
    { (N.toSubfield.toSubring.comap (v129527 C).subtype).map φ with
      inv_mem' := by
        rintro _ ⟨y, hy, rfl⟩
        by_cases c : φ y = 0
        · exact ⟨y, hy, by rw [c, inv_zero]⟩
        have e : 1 ≤ ‖(y : C)‖ := not_lt.1 (mt (hφ y).2 c)
        exact ⟨⟨(y : C)⁻¹, (norm_inv _).trans_le (inv_le_one_of_one_le₀ e)⟩, N.inv_mem hy, eq_inv_of_mul_eq_one_left (by
          rw [← map_mul, ← map_one φ]
          exact congrArg φ (Subtype.ext (inv_mul_cancel₀ (norm_pos_iff.1 (one_pos.trans_le e)))))⟩ }
  haveI : PerfectRing (r ⊥) p := .ofSurjective _ p (by
    rintro ⟨_, ⟨y, w223984⟩, hy, rfl⟩
    obtain ⟨a, rfl⟩ : ∃ a, algebraMap K C a = y := hy
    obtain ⟨b, hb⟩ := B.w323419 a w223984
    rw [map_sub, map_pow] at hb
    have w747348 : ‖algebraMap K C b‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) B.prime.ne_zero).1 (by
      rw [← norm_pow, ← sub_sub_cancel (algebraMap K C a) (_ ^ p)]; exact v796781 w223984 hb.le)
    exact ⟨⟨φ ⟨_, w747348⟩, _, ⟨b, rfl⟩, rfl⟩, Subtype.ext ((map_pow φ _ p).symm.trans (sub_eq_zero.1
      ((map_sub φ _ _).symm.trans ((hφ _).2 hb))).symm)⟩)
  haveI := PerfectRing.toPerfectField (r ⊥) p
  have alg : IsAlgebraic (r ⊥) (φ ⟨x, x1⟩) := by
    obtain ⟨f, w085608, hf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
    obtain ⟨j, hj, w382937⟩ := f.support.exists_max_image (fun i => ‖algebraMap K C (f.coeff i)‖) (Polynomial.support_nonempty.2 w085608)
    have w271445 := Polynomial.mem_support_iff.1 hj
    have le : ∀ i, algebraMap K C (f.coeff i / f.coeff j) ∈ v129527 C := fun i => by
      by_cases c : f.coeff i = 0
      · rw [c, zero_div, map_zero]; exact zero_mem _
      show ‖_‖ ≤ 1
      rw [map_div₀, norm_div]
      exact div_le_one_of_le₀ (w382937 i (Polynomial.mem_support_iff.2 c)) (norm_nonneg _)
    refine ⟨∑ i ∈ f.support, Polynomial.monomial i ⟨φ ⟨_, le i⟩, _, ⟨_, rfl⟩, rfl⟩, fun z => ?_, ?_⟩
    · have := congrArg (fun g => g.coeff j) z
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hj, if_true] at this
      simpa [w271445] using (hφ _).1 (congrArg Subtype.val this)
    · have e : ∑ i ∈ f.support, (⟨_, le i⟩ : v129527 C) * (⟨x, x1⟩ : v129527 C) ^ i = 0 := Subtype.ext (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum] at hf
        push_cast
        simp only [map_div₀, div_mul_eq_mul_div, ← Finset.sum_div, hf, zero_div])
      replace e := congrArg φ e
      simp only [map_sum, map_mul, map_pow, map_zero, Polynomial.aeval_monomial] at e ⊢
      exact e
  haveI := isAlgebraic_adjoin_simple alg.isIntegral
  haveI := Algebra.IsAlgebraic.perfectField (r ⊥) (L := (r ⊥)⟮φ ⟨x, x1⟩⟯)
  obtain ⟨u, hu⟩ := surjective_frobenius (r ⊥)⟮φ ⟨x, x1⟩⟯ p ⟨_, mem_adjoin_simple_self _ _⟩
  obtain ⟨y, w223984, y2⟩ := (adjoin_simple_le_iff (K := (r M).toIntermediateField (by
    rintro ⟨_, y, hy, rfl⟩; exact ⟨y, bot_le (a := M) hy, rfl⟩))).2 ⟨⟨x, x1⟩, hx, rfl⟩ u.2
  exact ⟨y, w223984, y.2, (hφ (⟨x, x1⟩ - y ^ p)).1 (by rw [map_sub, map_pow, y2, sub_eq_zero]; exact (congrArg Subtype.val hu).symm)⟩

end
end w581521.w527224.w408519
