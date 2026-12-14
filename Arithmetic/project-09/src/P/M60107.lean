import P.M42082

noncomputable section

namespace w439130.w824234.w213464

open MvPolynomial V.w052580

theorem v263823 {n : ℕ} (p : MvPolynomial ℕ ℤ) (w : ℕ → ℂ) (a : ℂ)
    (u : ℕ → MvPowerSeries (Fin n) ℂ)
    (hu : ∀ l, u l - MvPowerSeries.C (w l) ∈ Ideal.span (Set.range MvPowerSeries.X))
    (h₀ : aeval (v189870 a w) p = 0) (h₁ : aeval (v189870 a w) (pderiv 0 p) ≠ 0) :
    ∃ b : MvPowerSeries (Fin n) ℂ, aeval (v189870 b u) p = 0 ∧ MvPowerSeries.constantCoeff b = a := by
  set I : Ideal (MvPowerSeries (Fin n) ℂ) := Ideal.span (Set.range MvPowerSeries.X)
  have hI : ∀ c ∈ I, MvPowerSeries.constantCoeff c = 0 := by
    intro c hc
    refine (Ideal.span_le (I := RingHom.ker MvPowerSeries.constantCoeff)).2 ?_ hc
    rintro _ ⟨l, rfl⟩
    simp
  have hw : ∀ l, MvPowerSeries.constantCoeff (u l) = w l := by
    intro l
    have := hI _ (hu l)
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this
  have hc : (⇑MvPowerSeries.constantCoeff ∘ v189870 (MvPowerSeries.C a) u) = v189870 a w := by
    funext l
    cases l with
    | zero => simp
    | succ l => exact hw l
  have hm : (⇑(Ideal.Quotient.mk I) ∘ v189870 (MvPowerSeries.C a) u) =
      ⇑((Ideal.Quotient.mk I).comp MvPowerSeries.C) ∘ v189870 a w := by
    funext l
    cases l with
    | zero => rfl
    | succ l => exact Ideal.Quotient.eq.2 (hu l)
  have h₁' : (aeval (v189870 Polynomial.X fun l => Polynomial.C (u l)) p).eval (MvPowerSeries.C a) ∈
      I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, w915793, w677218, hm,
      ← w677218 ((Ideal.Quotient.mk I).comp MvPowerSeries.C), h₀, map_zero]
  have h₂' : IsUnit (Ideal.Quotient.mk I ((Polynomial.derivative
      (aeval (v189870 Polynomial.X fun l => Polynomial.C (u l)) p)).eval (MvPowerSeries.C a))) := by
    refine IsUnit.map _ ?_
    rw [w677677, w915793, MvPowerSeries.isUnit_iff_constantCoeff,
      w677218, hc]
    exact isUnit_iff_ne_zero.2 h₁
  obtain ⟨b, hb, hb'⟩ := w236194 I _ _ h₁' h₂'
  refine ⟨b, ?_, ?_⟩
  · rw [← w915793]
    exact hb
  · have := hI _ hb'
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this

theorem _root_.w439130.w824234.w959385 : w213464 := by
  intro hC N T Q x hT w665134 hR
  classical
  have : IsDomain (MvPowerSeries (Fin T.length) ℂ) := NoZeroDivisors.to_isDomain _
  let t : Fin T.length → MvPowerSeries (Fin T.length) ℂ :=
    fun l => MvPowerSeries.C (x (T.get l)) + MvPowerSeries.X l
  let u : ℕ → MvPowerSeries (Fin T.length) ℂ := fun l => if h : l < T.length then t ⟨l, h⟩ else 0
  have hu : ∀ l, u l - MvPowerSeries.C (v918387 T x l) ∈ Ideal.span (Set.range MvPowerSeries.X) := by
    intro l
    by_cases h : l < T.length
    · have hp : v918387 T x l = x (T.get ⟨l, h⟩) := by simp [v918387, h]
      simp only [u, h, ↓reduceDIte, hp, t, add_sub_cancel_left]
      exact Ideal.subset_span ⟨_, rfl⟩
    · have hp : v918387 T x l = 0 := by simp [v918387, h]
      simp [u, h, hp]
  have hcu : (⇑MvPowerSeries.constantCoeff ∘ u) = v918387 T x := by
    funext l
    by_cases h : l < T.length
    · simp [u, h, t, v918387]
    · simp [u, h, v918387]
  have w432456 : ∀ i, i < N → i ∉ T → ∃ b : MvPowerSeries (Fin T.length) ℂ,
      aeval (v189870 b u) (v107705.val (X : ℕ → MvPolynomial ℕ ℤ) (Q.getD i [])) = 0 ∧ MvPowerSeries.constantCoeff b = x i := by
    intro i hi w941877
    obtain ⟨h₀, h₁⟩ := (hR i hi).resolve_left w941877
    rw [v994837 hC] at h₀
    rw [v994837 hC, w572598 hC] at h₁
    exact v263823 _ _ _ u hu h₀ h₁
  choose! φ hφ hφ' using w432456
  let Φ : ℕ → MvPowerSeries (Fin T.length) ℂ := fun i =>
    if h : i ∈ T then t ⟨T.idxOf i, List.idxOf_lt_length_iff.2 h⟩ else φ i
  have w538297 : ∀ l : Fin T.length, Φ (T.get l) = t l := by
    intro l
    simp only [Φ, List.get_mem, ↓reduceDIte]
    exact congrArg t (Fin.ext (List.get_idxOf hT l))
  have w816570 : v918387 T Φ = u := by
    funext l
    by_cases h : l < T.length
    · rw [show u l = t ⟨l, h⟩ by simp [u, h], ← w538297]
      simp [v918387, h]
    · simp [v918387, u, h]
  have hconst : ∀ i < N, MvPowerSeries.constantCoeff (Φ i) = x i := by
    intro i hi
    by_cases w941877 : i ∈ T
    · simp only [Φ, w941877, ↓reduceDIte, t, map_add, MvPowerSeries.constantCoeff_C,
        MvPowerSeries.constantCoeff_X, add_zero]
      exact congrArg x (List.idxOf_get _)
    · simp only [Φ, w941877, ↓reduceDIte]
      exact hφ' i hi w941877
  have := RingHom.ker_isPrime
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom
  obtain ⟨z, hz⟩ := w814046 (RingHom.ker
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom)
  have hz' : ∀ f : MvPolynomial ℕ ℤ, aeval z f = 0 ↔ aeval Φ f = 0 := by
    intro f
    rw [← MvPolynomial.aeval_map_algebraMap (A := ℚ) z f, hz, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_map_algebraMap]
  refine ⟨z, ?_, ?_, ?_⟩
  ·
    rw [w597018, algebraicIndependent_iff]
    intro g hg
    have h : aeval Φ (rename T.get g) = 0 := by
      have := (hz (rename T.get g)).1 (by rw [aeval_rename]; exact hg)
      simpa using this
    rw [aeval_rename] at h
    have hΦ : Φ ∘ T.get = t := funext w538297
    rw [hΦ] at h
    exact (algebraicIndependent_iff.1 (w185930 fun l => x (T.get l))) g h
  ·
    intro i hi
    by_cases w941877 : i ∈ T
    · exact Or.inl w941877
    have w334834 : Φ i = φ i := by simp [Φ, w941877]
    refine Or.inr ⟨?_, ?_⟩
    · rw [v994837 hC, w761917, hz', ← w761917, w816570, w334834]
      exact hφ i hi w941877
    · rw [v994837 hC, w761917, Ne, hz', ← w761917, w816570, w572598 hC]
      intro h0
      have := congrArg MvPowerSeries.constantCoeff h0
      rw [w677218, map_zero, v715171, hconst i hi, hcu] at this
      have h₂ := ((hR i hi).resolve_left w941877).2
      rw [v994837 hC, w572598 hC] at h₂
      exact h₂ this
  ·
    intro f hf
    have h : aeval Φ (rename (Fin.val : Fin N → ℕ) f) = 0 := by
      rw [← hz', aeval_rename]
      exact hf
    have := congrArg MvPowerSeries.constantCoeff h
    rw [w677218, map_zero, aeval_rename] at this
    have w990265 : ((⇑MvPowerSeries.constantCoeff ∘ Φ) ∘ Fin.val) = fun i : Fin N => x i :=
      funext fun i => hconst i i.2
    rwa [w990265] at this

end w439130.w824234.w213464
