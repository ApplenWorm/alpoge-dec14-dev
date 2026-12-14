import P.M31198

namespace w439130.w705092.w541206.w911996

open NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing Filter Topology

section Completion

variable {K : Type} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))

private lemma w832037 {x y : p.adicCompletion K} :
    ‖x‖ < ‖y‖ ↔ Valued.v x < Valued.v y := by
  rw [FinitePlace.norm_def, FinitePlace.norm_def, NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal p)).lt_iff_lt

private lemma w584583 {x y : p.adicCompletion K} :
    ‖x‖ ≤ ‖y‖ ↔ Valued.v x ≤ Valued.v y := by
  rw [FinitePlace.norm_def, FinitePlace.norm_def, NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal p)).le_iff_le

private lemma w076176 {x : p.adicCompletion K} :
    ‖x‖ ≤ 1 ↔ x ∈ p.adicCompletionIntegers K := by
  have h := w584583 p (x := x) (y := 1)
  rwa [norm_one, map_one, ← mem_adicCompletionIntegers] at h

private lemma w335776 {x y : p.adicCompletion K} (h : ‖x - y‖ < ‖y‖) :
    ‖x‖ = ‖y‖ := by
  rw [w832037] at h
  rw [FinitePlace.norm_def, FinitePlace.norm_def, Valuation.map_eq_of_sub_lt _ h]

private lemma w986431 :
    IsAdicComplete (maximalIdeal (p.adicCompletionIntegers K)) (p.adicCompletionIntegers K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (p.adicCompletionIntegers K)
  set r := ‖(ϖ : p.adicCompletion K)‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by
    have h := w832037 p (x := (ϖ : p.adicCompletion K)) (y := 1)
    rw [norm_one, map_one] at h
    refine h.2 (lt_of_le_of_ne ((adicCompletionIntegers.integers K p).map_le_one ϖ) fun h1 => ?_)
    exact hϖ.not_isUnit (adicCompletionIntegers.isUnit_iff_valued_eq_one.2 h1)
  have hmem : ∀ (n : ℕ) (x : p.adicCompletionIntegers K),
      x ∈ maximalIdeal (p.adicCompletionIntegers K) ^ n ↔ ‖(x : p.adicCompletion K)‖ ≤ r ^ n := by
    intro n x
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      ← (adicCompletionIntegers.integers K p).le_iff_dvd, ← w584583]
    simp [r, norm_pow]
  have w245098 : ∀ (n : ℕ) (x y : p.adicCompletionIntegers K),
      x ≡ y [SMOD (maximalIdeal (p.adicCompletionIntegers K) ^ n •
        ⊤ : Submodule (p.adicCompletionIntegers K) (p.adicCompletionIntegers K))] ↔
        ‖(x : p.adicCompletion K) - y‖ ≤ r ^ n := by
    intro n x y
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hmem]
    simp
  refine (isAdicComplete_iff _ _).2 ⟨⟨fun x hx => ?_⟩, ⟨fun f hf => ?_⟩⟩
  · have hle : ∀ n : ℕ, ‖(x : p.adicCompletion K)‖ ≤ r ^ n := fun n => by
      simpa using (w245098 n x 0).1 (hx n)
    have h0 : ‖(x : p.adicCompletion K)‖ ≤ 0 :=
      ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) hle
    exact Subtype.ext (by simpa using norm_le_zero_iff.1 h0)
  · set u : ℕ → p.adicCompletion K := fun n => (f n : p.adicCompletion K)
    have hu : ∀ m n, m ≤ n → ‖u m - u n‖ ≤ r ^ m := fun m n hmn => (w245098 m _ _).1 (hf hmn)
    have hc : CauchySeq u := cauchySeq_of_le_geometric r 1 hr1 fun n => by
      rw [dist_eq_norm, one_mul]
      exact hu n (n + 1) n.le_succ
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
    have w676600 : l ∈ p.adicCompletionIntegers K := by
      have w005232 : IsClosed {x : p.adicCompletion K | ‖x‖ ≤ 1} :=
        isClosed_le continuous_norm continuous_const
      have := w005232.mem_of_tendsto hl (Eventually.of_forall fun n => (w076176 p).2 (f n).2)
      exact (w076176 p).1 this
    refine ⟨⟨l, w676600⟩, fun n => (w245098 n _ _).2 ?_⟩
    have ht : Tendsto (fun k => ‖u n - u k‖) atTop (𝓝 ‖u n - l‖) :=
      (tendsto_const_nhds.sub hl).norm
    exact le_of_tendsto ht (eventually_atTop.2 ⟨n, fun k hk => hu n k hk⟩)

end Completion

theorem w332161 : v761457 := by
  intro F E _ _ _ _ _ _ w O hO v w573381
  obtain ⟨w', hw', hvw⟩ := w573381
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  set p := w'.maximalIdeal with hp
  set P := v.maximalIdeal with hP
  have : P.asIdeal.LiesOver p.asIdeal := ⟨hvw.symm⟩
  have hg := uniformContinuous_algebraMap_liesOver (A := 𝓞 F) (B := 𝓞 E) F E p P
  let f : WithVal (p.valuation F) →+* P.adicCompletion E :=
    (adicCompletion.equiv E P).symm.toRingHom.comp
      (UniformSpace.Completion.coeRingHom.comp (algebraMap _ (WithVal (P.valuation E))))
  have hf : Continuous f :=
    (adicCompletion.continuous_ofCompletion E P).comp
      ((UniformSpace.Completion.continuous_coe _).comp hg.continuous)
  let τ : p.adicCompletion F →+* P.adicCompletion E :=
    (UniformSpace.Completion.extensionHom f hf).comp (adicCompletion.equiv F p).toRingHom
  have hτ : Continuous τ :=
    UniformSpace.Completion.continuous_extension.comp (adicCompletion.continuous_toCompletion F p)
  have w443867 : ∀ x : F, τ (FinitePlace.embedding p x) = FinitePlace.embedding P (algebraMap F E x) := by
    intro x
    simp [τ, f, FinitePlace.embedding_apply, UniformSpace.Completion.extensionHom_coe]
    rfl
  have hρ : ∀ a : O, FinitePlace.embedding p (a : F) ∈ p.adicCompletionIntegers F := fun a => by
    rw [← w076176, hp, FinitePlace.norm_embedding_eq]
    exact (hO a).1 a.2
  let ρ : O →+* p.adicCompletionIntegers F :=
    ((FinitePlace.embedding p).comp O.subtype).codRestrict _ hρ
  refine ⟨p.adicCompletionIntegers F, p.adicCompletion F, P.adicCompletion E, inferInstance,
    inferInstance, inferInstance, w986431 p, inferInstance,
    inferInstance, (adicCompletionIntegers.integers F p).isFractionRing, inferInstance, ρ,
    FinitePlace.embedding p, τ, FinitePlace.embedding P, ?_, ?_, ?_⟩
  · ext a
    rfl
  · exact RingHom.ext w443867
  intro a b hab
  have hrange : b ∈ (algebraMap (p.adicCompletionIntegers F) (p.adicCompletion F)).range ↔
      b ∈ p.adicCompletionIntegers F :=
    ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨b, h⟩, rfl⟩⟩
  rw [hrange, ← w076176, ← FinitePlace.norm_embedding_eq, ← hP]
  rcases eq_or_ne b 0 with rfl | hb
  · obtain rfl : a = 0 := by simpa using hab
    exact ⟨by simp, 0, by simp⟩
  have w843468 : τ b ≠ 0 := (map_ne_zero τ).2 hb
  have hopen : IsOpen ({y | ‖y - b‖ < ‖b‖} ∩ τ ⁻¹' {z | ‖z - τ b‖ < ‖τ b‖}) :=
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).preimage hτ)
  obtain ⟨c, hc1, w009678⟩ := (p.denseRange_algebraMap F).exists_mem_open hopen
    ⟨b, show ‖b - b‖ < ‖b‖ by rw [sub_self, norm_zero]; exact norm_pos_iff.2 hb,
      show ‖τ b - τ b‖ < ‖τ b‖ by rw [sub_self, norm_zero]; exact norm_pos_iff.2 w843468⟩
  have h1 : ‖FinitePlace.embedding p c‖ = ‖b‖ := w335776 p hc1
  have h2 : ‖FinitePlace.embedding P (algebraMap F E c)‖ = ‖FinitePlace.embedding P a‖ := by
    rw [← w443867, hab]
    exact w335776 P w009678
  have w462571 : ‖FinitePlace.embedding P (algebraMap F E c)‖ =
      ‖FinitePlace.embedding p c‖ ^ (P.asIdeal.ramificationIdx (𝓞 F) * P.asIdeal.inertiaDeg (𝓞 F)) := by
    simpa only [FinitePlace.equivHeightOneSpectrum_symm_apply] using
      FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap p P c
  have hef : P.asIdeal.ramificationIdx (𝓞 F) * P.asIdeal.inertiaDeg (𝓞 F) ≠ 0 :=
    (mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 F)) (P.asIdeal.inertiaDeg_pos (𝓞 F))).ne'
  refine ⟨?_, c, ?_⟩
  · rw [← h2, w462571, pow_le_one_iff_of_nonneg (norm_nonneg _) hef, h1]
  · rw [← FinitePlace.norm_embedding_eq, ← hP, ← h2]

end w439130.w705092.w541206.w911996
