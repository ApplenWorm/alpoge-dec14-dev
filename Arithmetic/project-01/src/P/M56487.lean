module
public import P.M15454

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial NumberField Height Module

private lemma w589921 (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [NumberField L']
    [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') {s₀ : L} {H B w859874 : ℝ}
    (hB : 0 ≤ B) (hLc : 0 ≤ w859874) (hH : B < H) {N : ℕ} (w595136 : 0 < N) (hN1 : Real.exp H ≤ N)
    (hN2 : (N : ℝ) ≤ Real.exp (H + 1)) (hint : ∀ a, IsIntegral ℤ (s₀ * t a))
    (w171174 : ∀ j, IsIntegral ℤ (algebraMap L L' s₀ ^ 𝒞.wt j * y j))
    (w766263 : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B)
    (hy : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp w859874 * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :
    (∀ v, IsIntegral ℤ (𝒞.w346830 s₀ t y v)) ∧
    (∀ (φ : L' →+* ℂ) v, ‖φ (𝒞.w346830 s₀ t y v)‖ ≤
      Real.exp (w859874 + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    (∀ v, 𝒞.w346830 (s₀ / N) t y v = 𝒞.w346830 s₀ t y v / (N : L') ^ 𝒞.v668546 v) ∧
    (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-(B + 1)) ≤ ‖φ (𝒞.w346830 (s₀ / N) t y (Sum.inl a))‖) ∧
      ∀ v, ‖φ (𝒞.w346830 (s₀ / N) t y v)‖ ≤ Real.exp (w859874 + B * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    ∀ v, logHeight₁ (𝒞.w346830 (s₀ / N) t y v) ≤
      finrank ℚ L' * (w859874 + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)) +
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (H + 1)) := by
  classical
  have w252779 : 0 ≤ H + B := by linarith
  have w812651 : (0 : ℝ) < N := by exact_mod_cast w595136
  have hw0 : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have w974735 : ∀ (φ : L' →+* ℂ) a, ‖φ (algebraMap L L' (s₀ * t a))‖ ≤ Real.exp (H + B) := by
    intro φ a
    obtain ⟨-, _, h⟩ := w766263 (φ.comp (algebraMap L L'))
    exact w548854 (h a)
  have hxt : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.w346830 s₀ t y v)‖ ≤ Real.exp (w859874 + (H + B) * 𝒞.v668546 v) := by
    intro φ v
    rcases v with a | j
    · simp only [Cone.w346830, Sum.elim_inl, Cone.v668546, Nat.cast_one, mul_one]
      exact (w974735 φ a).trans (Real.exp_le_exp.mpr (by linarith))
    · simp only [Cone.w346830, Sum.elim_inr, Cone.v668546, map_mul, map_pow, norm_mul,
        norm_pow]
      have w443210 : 0 ≤ ⨆ a, ‖φ (algebraMap L L' (t a))‖ :=
        Real.iSup_nonneg fun _ => norm_nonneg _
      have hsup : ‖φ (algebraMap L L' s₀)‖ * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ≤
          Real.exp (H + B) := by
        rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
        refine Real.iSup_le (fun a => ?_) (Real.exp_pos _).le
        have := w974735 φ a
        rwa [map_mul, map_mul, norm_mul] at this
      calc ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j * ‖φ (y j)‖
          ≤ ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j *
              (Real.exp w859874 * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :=
            mul_le_mul_of_nonneg_left (hy φ j) (by positivity)
        _ = Real.exp w859874 *
              (‖φ (algebraMap L L' s₀)‖ * ⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := by
            ring
        _ ≤ Real.exp w859874 * Real.exp (H + B) ^ 𝒞.wt j := by
            gcongr
        _ = Real.exp (w859874 + (H + B) * 𝒞.wt j) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            ring
  have w157548 : ∀ v, 𝒞.w346830 (s₀ / N) t y v =
      𝒞.w346830 s₀ t y v / (N : L') ^ 𝒞.v668546 v := by
    rintro (a | j)
    · simp only [Cone.w346830, Sum.elim_inl, Cone.v668546, pow_one, map_mul, map_div₀,
        map_natCast]
      ring
    · simp only [Cone.w346830, Sum.elim_inr, Cone.v668546, map_div₀, map_natCast, div_pow]
      ring
  have w646132 : ∀ v, Real.exp (H * 𝒞.v668546 v) ≤ (N : ℝ) ^ 𝒞.v668546 v := by
    intro v
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hN1 _
  have w387286 : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.w346830 s₀ t y v)‖ ≤ Real.exp (w859874 + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) := by
    intro φ v
    refine (hxt φ v).trans (Real.exp_le_exp.mpr ?_)
    have := w141432 𝒞 v
    nlinarith
  have w501644 : ∀ v, IsIntegral ℤ (𝒞.w346830 s₀ t y v) := by
    rintro (a | j)
    · simp only [Cone.w346830, Sum.elim_inl]
      exact (hint a).map (algebraMap L L').toIntAlgHom
    · simpa [Cone.w346830] using w171174 j
  refine ⟨w501644, w387286, w157548, fun φ => ⟨?_, fun v => ?_⟩, fun v => ?_⟩
  · obtain ⟨a, ha, -⟩ := w766263 (φ.comp (algebraMap L L'))
    refine ⟨a, ?_⟩
    rw [w157548]
    simp only [Cone.w346830, Sum.elim_inl, Cone.v668546, pow_one, map_div₀, map_natCast,
      norm_div, Complex.norm_natCast]
    have h1 : Real.exp (H - B) ≤ ‖φ (algebraMap L L' (s₀ * t a))‖ :=
      w102531 (by linarith) ha
    rw [le_div_iff₀ w812651]
    calc Real.exp (-(B + 1)) * N ≤ Real.exp (-(B + 1)) * Real.exp (H + 1) := by gcongr
      _ = Real.exp (H - B) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := h1
  · rw [w157548, map_div₀, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast,
      div_le_iff₀ (by positivity)]
    calc ‖φ (𝒞.w346830 s₀ t y v)‖ ≤ Real.exp (w859874 + (H + B) * 𝒞.v668546 v) := hxt φ v
      _ = Real.exp (w859874 + B * 𝒞.v668546 v) * Real.exp (H * 𝒞.v668546 v) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (w859874 + B * (1 + ∑ j, (𝒞.wt j : ℝ))) * (N : ℝ) ^ 𝒞.v668546 v := by
          gcongr
          · exact w141432 𝒞 v
          · exact w646132 v
  · rw [w157548, div_eq_mul_inv]
    have w587115 : Real.log N ≤ H + 1 := by
      rw [Real.log_le_iff_le_exp w812651]
      exact hN2
    have w248166 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast w595136)
    have hW := w141432 𝒞 v
    have h1 := w103100 (w501644 v)
      (by positivity : (0 : ℝ) ≤ w859874 + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) (w387286 · v)
    have h2 : logHeight₁ (((N : L') ^ 𝒞.v668546 v)⁻¹) ≤
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (finrank ℚ L' * (H + 1)) := by
      rw [logHeight₁_inv, logHeight₁_pow]
      have h3 := w911407 (K := L') N w595136.ne'
      have hd : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
      have h4 : logHeight₁ (N : L') ≤ finrank ℚ L' * (H + 1) :=
        h3.trans (mul_le_mul_of_nonneg_left w587115 hd)
      exact mul_le_mul hW h4 (zero_le_logHeight₁ _) (by linarith)
    calc logHeight₁ (𝒞.w346830 s₀ t y v * ((N : L') ^ 𝒞.v668546 v)⁻¹)
        ≤ logHeight₁ (𝒞.w346830 s₀ t y v) + logHeight₁ (((N : L') ^ 𝒞.v668546 v)⁻¹) :=
          logHeight₁_mul_le _ _
      _ ≤ _ := by nlinarith

private lemma w108521 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

private lemma w531390 {L' : Type} [Field L'] [NumberField L'] {ι : Type}
    [Fintype ι] (g : ℕ)
    (u : ι → L') {s' : L'} (hs' : s' ≠ 0) {H' B' bu w327192 : ℝ} (hB' : 0 ≤ B') (w837062 : B' < H')
    {N : ℕ} (w595136 : 0 < N) (hN1 : Real.exp H' ≤ N) (hN2 : (N : ℝ) ≤ Real.exp (H' + 1))
    (hint : ∀ f, IsIntegral ℤ (s' * u f))
    (w766263 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B')
    (w382363 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * bu)
    (w182151 : ∀ (ω : ι → L') (B : ℝ), (∀ φ : L' →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L' →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L', ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (w327192 * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L'), A f] ≤ w327192 * (∑ f', logHeight ![(1 : L'), ω f'] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B + 1))) :
    ∃ (G : L') (A : ι → L'), G ≠ 0 ∧ ∑ f, A f * u f ^ g = G ^ g ∧
      (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖) ∧
        ∀ f, ‖φ (u f / G)‖ ≤ Real.exp B') ∧
      (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (|w327192| * (B' + 2))) ∧
      logHeight ![(1 : L'), G] ≤ finrank ℚ L' * (2 * H' + B' + 1 + bu) ∧
      ∀ f, logHeight ![(1 : L'), A f] ≤
        |w327192| * (Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2)) := by
  classical
  have w812651 : (N : L') ≠ 0 := by exact_mod_cast w595136.ne'
  have w751008 : (0 : ℝ) < N := by exact_mod_cast w595136
  have w587115 : Real.log N ≤ H' + 1 := by
    rw [Real.log_le_iff_le_exp w751008]; exact hN2
  set G : L' := (N : L') / s' with hG
  have w736210 : G ≠ 0 := div_ne_zero w812651 hs'
  have hω : ∀ f, u f / G = s' * u f / N := by
    intro f; rw [hG]; field_simp
  have hnorm : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ = ‖φ (s' * u f)‖ / N := by
    intro φ f; rw [hω, map_div₀, norm_div, map_natCast, Complex.norm_natCast]
  have w974735 : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ ≤ Real.exp B' := by
    intro φ f
    obtain ⟨_, _, h2⟩ := w766263 φ
    rw [hnorm, div_le_iff₀ w751008]
    calc ‖φ (s' * u f)‖ ≤ Real.exp (H' + B') := w548854 (h2 f)
      _ = Real.exp B' * Real.exp H' := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp B' * N := by gcongr
  have w800715 : ∀ φ : L' →+* ℂ, ∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖ := by
    intro φ
    obtain ⟨f, h1, _⟩ := w766263 φ
    refine ⟨f, ?_⟩
    rw [hnorm, le_div_iff₀ w751008]
    calc Real.exp (-(B' + 1)) * N ≤ Real.exp (-(B' + 1)) * Real.exp (H' + 1) := by gcongr
      _ = Real.exp (H' - B') := by rw [← Real.exp_add]; ring_nf
      _ ≤ ‖φ (s' * u f)‖ := w102531 (by linarith) h1
  obtain ⟨A, hA1, hA2, w427030⟩ := w182151 (fun f => u f / G) (B' + 1) (fun φ => by simpa using w800715 φ)
    (fun φ f => (w974735 φ f).trans (Real.exp_le_exp.mpr (by linarith)))
  have hn : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hhN : logHeight₁ (N : L') ≤ finrank ℚ L' * (H' + 1) :=
    (w911407 N w595136.ne').trans (mul_le_mul_of_nonneg_left w587115 hn)
  have w905690 : ∀ f, logHeight₁ (s' * u f) ≤ finrank ℚ L' * (H' + B') := by
    intro f
    refine w103100 (hint f) (by linarith) fun φ => ?_
    obtain ⟨_, _, h2⟩ := w766263 φ
    exact w548854 (h2 f)
  have w252653 : ∀ f, logHeight₁ (u f / G) ≤ finrank ℚ L' * (2 * H' + B' + 1) := by
    intro f
    rw [hω, div_eq_mul_inv]
    calc logHeight₁ (s' * u f * (N : L')⁻¹)
        ≤ logHeight₁ (s' * u f) + logHeight₁ ((N : L')⁻¹) := logHeight₁_mul_le _ _
      _ = logHeight₁ (s' * u f) + logHeight₁ (N : L') := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * (H' + 1) := add_le_add (w905690 f) hhN
      _ = finrank ℚ L' * (2 * H' + B' + 1) := by ring
  have hdisc : 0 ≤ Real.log |(discr L' : ℝ)| := by
    apply Real.log_nonneg
    have h0 := NumberField.discr_ne_zero L'
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  refine ⟨G, A, w736210, ?_, fun φ => ⟨w800715 φ, w974735 φ⟩, ?_, ?_, ?_⟩
  · have hu' : ∀ f, u f = G * (u f / G) := fun f => by field_simp
    calc ∑ f, A f * u f ^ g = ∑ f, G ^ g * (A f * (u f / G) ^ g) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          conv_lhs => rw [hu' f]
          ring
      _ = G ^ g := by rw [← Finset.mul_sum, hA1, mul_one]
  · intro φ f
    refine (hA2 φ f).trans (Real.exp_le_exp.mpr ?_)
    have : w327192 * (B' + 1 + 1) ≤ |w327192| * (B' + 1 + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    linarith
  · rw [w108521]
    let φ₀ : L' →+* ℂ := (Classical.arbitrary (InfinitePlace L')).embedding
    obtain ⟨f, h1, _⟩ := w766263 φ₀
    have w479733 : s' * u f ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero, Real.log_zero] at h1
      linarith
    have huf : u f ≠ 0 := right_ne_zero_of_mul w479733
    have w945427 : logHeight₁ s' ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * bu := by
      calc logHeight₁ s' = logHeight₁ (s' * u f * (u f)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ huf, mul_one]
        _ ≤ logHeight₁ (s' * u f) + logHeight₁ (u f)⁻¹ := logHeight₁_mul_le _ _
        _ = logHeight₁ (s' * u f) + logHeight₁ (u f) := by rw [logHeight₁_inv]
        _ ≤ _ := add_le_add (w905690 f) (w382363 f)
    calc logHeight₁ G = logHeight₁ ((N : L') * s'⁻¹) := by rw [hG, div_eq_mul_inv]
      _ ≤ logHeight₁ (N : L') + logHeight₁ s'⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ (N : L') + logHeight₁ s' := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + 1) + (finrank ℚ L' * (H' + B') + finrank ℚ L' * bu) :=
          add_le_add hhN w945427
      _ = finrank ℚ L' * (2 * H' + B' + 1 + bu) := by ring
  · intro f
    have hsum : ∑ f', logHeight ![(1 : L'), u f' / G] ≤
        Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) := by
      simp_rw [w108521]
      calc ∑ f', logHeight₁ (u f' / G) ≤ ∑ _f' : ι, finrank ℚ L' * (2 * H' + B' + 1) :=
            Finset.sum_le_sum fun f' _ => w252653 f'
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs0 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] :=
      Finset.sum_nonneg fun f' _ => logHeight_nonneg _
    have w966046 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (B' + 1 + 1) := by
      have : 0 ≤ (finrank ℚ L' : ℝ) * (B' + 1 + 1) := mul_nonneg hn (by linarith)
      linarith
    calc logHeight ![(1 : L'), A f] ≤ w327192 * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) := w427030 f
      _ ≤ |w327192| * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) w966046
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have : (finrank ℚ L' : ℝ) * (B' + 1 + 1) = finrank ℚ L' * (B' + 2) := by ring
          linarith

theorem w589879 : w100674 := by
  intro w555707 hBS w182151 w147088 w536993 𝒞 g d K a₀ α
  obtain ⟨CP, w095606⟩ := w555707 d
  obtain ⟨w450218, hCB⟩ := hBS d 𝒞.θ
  obtain ⟨w785711, w009395⟩ := hBS d 𝒞.Φ
  obtain ⟨w327192, w858106⟩ := w182151 d g 𝒞.Φ
  obtain ⟨w473844, w686387⟩ := w147088 𝒞
  obtain ⟨w359147, hCD⟩ := w536993 𝒞 d
  obtain ⟨P, w799076⟩ : ∃ P : ℝ, P = |CP| := ⟨_, rfl⟩
  obtain ⟨B, w332491⟩ : ∃ B : ℝ, B = |w450218| := ⟨_, rfl⟩
  obtain ⟨B', w162204⟩ : ∃ B' : ℝ, B' = |w785711| := ⟨_, rfl⟩
  obtain ⟨Z, w508491⟩ : ∃ Z : ℝ, Z = |w327192| := ⟨_, rfl⟩
  obtain ⟨w859874, w892231⟩ : ∃ w859874 : ℝ, w859874 = |w473844| := ⟨_, rfl⟩
  obtain ⟨w352017, w515076⟩ : ∃ w352017 : ℝ, w352017 = 1 + ∑ j, (𝒞.wt j : ℝ) := ⟨_, rfl⟩
  obtain ⟨k, w082246⟩ : ∃ k : ℝ, k = (𝒞.k₁ : ℝ) := ⟨_, rfl⟩
  obtain ⟨w785121, w742191⟩ : ∃ w785121 : ℝ, w785121 = ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    ⟨_, rfl⟩
  obtain ⟨w121532, w379774⟩ : ∃ w121532 : ℕ, w121532 = ∑ f, (𝒞.W f).totalDegree := ⟨_, rfl⟩
  obtain ⟨w632472, w401854⟩ : ∃ w632472 : ℝ, w632472 = w859874 + B * w352017 := ⟨_, rfl⟩
  obtain ⟨w351293, w311917⟩ : ∃ w351293 : ℝ, w351293 = Real.log (w785121 + 1) + w632472 * w121532 := ⟨_, rfl⟩
  obtain ⟨Δ, w963605⟩ : ∃ Δ : ℝ, Δ = d * (|K| + |w359147|) := ⟨_, rfl⟩
  obtain ⟨C₁, w553469⟩ : ∃ C₁ : ℝ, C₁ = (P + B + 1) * (Δ + d + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨C₂, w971521⟩ : ∃ C₂ : ℝ, C₂ = B' * (d * (C₁ * k + k + w351293) + Δ + 1) + B' + 1 :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := w799076 ▸ abs_nonneg _
  have hB0 : 0 ≤ B := w332491 ▸ abs_nonneg _
  have w031107 : 0 ≤ B' := w162204 ▸ abs_nonneg _
  have w019127 : 0 ≤ Z := w508491 ▸ abs_nonneg _
  have w593899 : 0 ≤ w859874 := w892231 ▸ abs_nonneg _
  have w537358 : 1 ≤ w352017 := by
    have : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [w515076]; linarith
  have w532320 : 0 ≤ k := w082246 ▸ Nat.cast_nonneg _
  have w713790 : 0 ≤ w785121 :=
    w742191 ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have w875584 : 0 ≤ w632472 := by rw [w401854]; positivity
  have w814089 : 0 ≤ w351293 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ w785121 + 1 by linarith)
    rw [w311917]; positivity
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have w647932 : 0 ≤ Δ := by rw [w963605]; positivity
  have hC₁ : P + B + 2 ≤ C₁ := by
    have : (P + B + 1) * 1 ≤ (P + B + 1) * (Δ + d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [w553469]; linarith
  have hC₂ : B' + 1 ≤ C₂ := by
    have : 0 ≤ B' * (d * (C₁ * k + k + w351293) + Δ + 1) := by
      have : 0 ≤ C₁ * k := mul_nonneg (by linarith) w532320
      positivity
    rw [w971521]; linarith
  obtain ⟨C, w517777⟩ : ∃ C : ℝ, C = (P + 1) + (w632472 + B + 1) + (B' + 1) + Z * (B' + 2) +
    (2 * C₁ + P + 1) + (w632472 + w352017 + 2 * w352017 * C₁) + (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + w351293) +
    Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := ⟨_, rfl⟩
  have w660618 : 0 ≤ Z * (B' + 2) := by positivity
  have w051239 : 0 ≤ Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := by
    have : 0 ≤ C₂ := by linarith
    positivity
  have w506240 : 0 ≤ 2 * w352017 * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have w633647 : 0 ≤ 2 * k * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have w970699 : P + 1 ≤ C ∧ w632472 + B + 1 ≤ C ∧ B' + 1 ≤ C ∧ Z * (B' + 2) ≤ C ∧
      2 * C₁ + P + 1 ≤ C ∧ w632472 + w352017 + 2 * w352017 * C₁ ≤ C ∧
      2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + w351293 ≤ C ∧
      Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) ≤ C := by
    have w215285 : 0 ≤ C₁ := by linarith only [hC₁, hP0, hB0]
    have w628665 : 0 ≤ C₂ := by linarith only [hC₂, w031107]
    rw [w517777]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hP0, hB0, w031107, w660618, w051239, w215285, w628665, w506240, w633647, w875584, w814089, w537358, w532320]
  obtain ⟨w541847, w436390, w619659, w321516, w056776, w541539, w868705, hCA⟩ := w970699
  have w670607 : CP ≤ P := w799076 ▸ le_abs_self CP
  have w076930 : w450218 ≤ B := w332491 ▸ le_abs_self w450218
  have w499461 : w785711 ≤ B' := w162204 ▸ le_abs_self w785711
  have w147599 : w473844 ≤ w859874 := w892231 ▸ le_abs_self w473844
  have w270783 : w859874 + B * (1 + ∑ j, (𝒞.wt j : ℝ)) = w632472 := by rw [w401854, w515076]
  refine ⟨C, ?_⟩
  intro L L' _ _ _ _ _ t y w926297
  obtain ⟨w795580, hgen, hrel, -, w846707, ⟨f₀, hf₀⟩, hdisc⟩ := w926297
  have w555278 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have w615382 : (1 : ℝ) ≤ finrank ℚ L' := by
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L')
  have w890607 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast w795580
  have w632629 : 0 ≤ w256841 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨T, w954161⟩ : ∃ T : ℝ, T = w256841 t + 1 := ⟨_, rfl⟩
  rw [← w954161]
  rw [← w954161] at hdisc
  have w857782 : 1 ≤ T := by linarith only [w632629, w954161]
  have w774704 : logHeight t + finrank ℚ L = finrank ℚ L * T := by
    rw [w954161, w256841]
    field_simp
  obtain ⟨w244574, hDL, w783252⟩ := w446469 w795580 w857782 w774704 hdisc (hCD L L' w795580 t y hgen hrel)
  rw [← w963605] at hDL w783252
  have w028555 : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast w244574
  have w441888 : logHeight t ≤ d * T := by
    have := mul_le_mul_of_nonneg_right w028555 (by linarith only [w857782] : (0 : ℝ) ≤ T)
    linarith only [this, w774704, w555278]
  have w149994 : 0 ≤ Real.log |(discr L : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L
    exact_mod_cast Int.one_le_abs this)
  have w607661 : 0 ≤ Real.log |(discr L' : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L'
    exact_mod_cast Int.one_le_abs this)
  obtain ⟨H, w736681⟩ : ∃ H : ℝ, H = C₁ * T := ⟨_, rfl⟩
  have w359260 : C₁ ≤ H := by
    have := mul_le_mul_of_nonneg_left w857782 (show 0 ≤ C₁ by linarith only [hC₁, hP0, hB0])
    rw [w736681]; linarith only [this]
  have w767865 : P + B + 2 ≤ H := hC₁.trans w359260
  have w152520 : 0 ≤ H := by linarith only [w767865, hP0, hB0]
  have w433457 : P * (Δ + 1) ≤ C₁ := by
    have : 0 ≤ P * d + (B + 1) * (Δ + d + 1) := by positivity
    rw [w553469]; linarith only [this]
  have w615951 : B * (d + Δ + 1) ≤ C₁ := by
    have : 0 ≤ (P + 1) * (Δ + d + 1) := by positivity
    rw [w553469]; linarith only [this]
  have w021751 : ∀ D : ℝ, 0 ≤ D → D ≤ Δ * T → CP * (D + 1) ≤ H := by
    intro D hD0 hD
    calc CP * (D + 1) ≤ P * (D + 1) := mul_le_mul_of_nonneg_right w670607 (by linarith only [hD0])
      _ ≤ P * ((Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [hD, w857782]) hP0
      _ = (P * (Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right w433457 (by linarith only [w857782])
      _ = H := w736681.symm
  have w226937 : w450218 * (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H := by
    have h0 : 0 ≤ logHeight t + Real.log |(discr L : ℝ)| + 1 := by
      have := logHeight_nonneg t; linarith only [this, w149994]
    calc w450218 * (logHeight t + Real.log |(discr L : ℝ)| + 1)
        ≤ B * (logHeight t + Real.log |(discr L : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right w076930 h0
      _ ≤ B * ((d + Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [w441888, hDL, w857782]) hB0
      _ = (B * (d + Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right w615951 (by linarith only [w857782])
      _ = H := w736681.symm
  obtain ⟨N, w595136, hN1, hN2⟩ := w074167 w152520
  have w188591 : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr w595136.ne'
  obtain ⟨θ, w411643, w663229, w258792, w311785⟩ := w095606 L w244574 H (w021751 _ w149994 hDL)
  obtain ⟨θ', w805784, w884076, w047557, w790543⟩ := w095606 L' w795580 H (w021751 _ w607661 w783252)
  have w125438 : CP < H := by linarith only [w670607, w767865, hB0]
  obtain ⟨w510627, w775860, w376470, w353587⟩ := w434789 θ w411643 w125438 w663229 w258792 w311785 w595136 hN1 hN2
  obtain ⟨w391166, w456607, w330092, w153719⟩ :=
    w434789 θ' w805784 w125438 w884076 w047557 w790543 w595136 hN1 hN2
  have htne : t ≠ 0 := fun h => w846707 (by rw [h]; rfl)
  obtain ⟨s₀, hs₀, hint, w766263⟩ := hCB L w244574 t htne H w226937
  obtain ⟨w171174, hy⟩ := w686387 L L' t y hrel
  have w185738 : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B := by
    intro φ
    obtain ⟨a, h1, h2⟩ := w766263 φ
    exact ⟨a, by linarith only [h1, w076930], fun a' => (h2 a').trans (by linarith only [w076930])⟩
  have hy' : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp w859874 * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := fun φ j =>
    (hy φ j).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr w147599)
      (pow_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) _))
  have w689696 : B < H := by linarith only [w767865, hP0]
  obtain ⟨w278240, w596027, -, hxb, hxh⟩ :=
    w589921 𝒞 t y hB0 w593899 w689696 w595136 hN1 hN2 hint (w171174 s₀ hint) w185738 hy'
  rw [w270783] at hxb
  rw [← w515076] at hxh
  have w052339 : (N : L') ≠ 0 := Nat.cast_ne_zero.mpr w595136.ne'
  obtain ⟨u, w657862⟩ : ∃ u : 𝒞.Φ → L',
      u = fun f => aeval (𝒞.w346830 (s₀ / N) t y) (𝒞.W f) := ⟨_, rfl⟩
  have hW : ∀ f, aeval (𝒞.w346830 s₀ t y) (𝒞.W f) =
      (N : L') ^ 𝒞.k₁ * aeval (𝒞.w346830 (s₀ / N) t y) (𝒞.W f) := by
    intro f
    simp only [w946248, map_div₀, map_natCast, div_pow]
    field_simp
  have w108786 : ∀ (φ : L' →+* ℂ) f, ‖φ (aeval (𝒞.w346830 (s₀ / N) t y) (𝒞.W f))‖ ≤
      Real.exp w351293 := fun φ f => by
    have := w621120 𝒞 φ _ w875584 (hxb φ).2 f
    rwa [← w742191, ← w379774, ← w311917] at this
  obtain ⟨w229992, w942921⟩ := w559636 𝒞 _ _ w595136 w152520 w814089 hN2 w278240 hW w108786
  rw [← w082246] at w229992 w942921
  have w382363 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * (2 * k * (H + 1) + w351293) := by
    rw [w657862]; exact w229992
  have hsN : algebraMap L L' (s₀ / N) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hs₀ w188591)
  have w235109 : u ≠ 0 := by
    intro h
    have h' := congrFun h f₀
    simp only [w657862, w946248, Pi.zero_apply] at h'
    exact mul_ne_zero (pow_ne_zero _ hsN) hf₀ h'
  have w064433 : 0 ≤ k * (H + 1) + w351293 := by positivity
  have w867301 : logHeight u ≤ d * ((C₁ * k + k + w351293) * T) := by
    have h2 : k * (H + 1) + w351293 ≤ (C₁ * k + k + w351293) * T := by
      have a1 : k * 1 ≤ k * T := mul_le_mul_of_nonneg_left w857782 w532320
      have a2 : w351293 * 1 ≤ w351293 * T := mul_le_mul_of_nonneg_left w857782 w814089
      rw [w736681]; linarith only [a1, a2]
    rw [w657862]
    exact w942921.trans (mul_le_mul w890607 h2 w064433 w579870)
  obtain ⟨H', w155154⟩ : ∃ H' : ℝ, H' = C₂ * T := ⟨_, rfl⟩
  have w146623 : C₂ ≤ H' := by
    have := mul_le_mul_of_nonneg_left w857782 (show 0 ≤ C₂ by linarith only [hC₂, w031107])
    rw [w155154]; linarith only [this]
  have w231329 : 0 ≤ H' := by linarith only [w146623, hC₂, w031107]
  have w871886 : w785711 * (logHeight u + Real.log |(discr L' : ℝ)| + 1) ≤ H' := by
    have h0 : 0 ≤ logHeight u + Real.log |(discr L' : ℝ)| + 1 := by
      have := logHeight_nonneg u; linarith only [this, w607661]
    have w660186 : logHeight u + Real.log |(discr L' : ℝ)| + 1 ≤
        (d * (C₁ * k + k + w351293) + Δ + 1) * T := by linarith only [w867301, w783252, w857782]
    calc w785711 * (logHeight u + Real.log |(discr L' : ℝ)| + 1)
        ≤ B' * (logHeight u + Real.log |(discr L' : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right w499461 h0
      _ ≤ B' * ((d * (C₁ * k + k + w351293) + Δ + 1) * T) := mul_le_mul_of_nonneg_left w660186 w031107
      _ = (B' * (d * (C₁ * k + k + w351293) + Δ + 1)) * T := by ring
      _ ≤ C₂ * T := by
          have : B' * (d * (C₁ * k + k + w351293) + Δ + 1) ≤ C₂ := by rw [w971521]; linarith only [w031107]
          exact mul_le_mul_of_nonneg_right this (by linarith only [w857782])
      _ = H' := w155154.symm
  obtain ⟨s', hs', hint', w675539⟩ := w009395 L' w795580 u w235109 H' w871886
  have w042436 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B' := by
    intro φ
    obtain ⟨f, h1, h2⟩ := w675539 φ
    exact ⟨f, by linarith only [h1, w499461], fun f' => (h2 f').trans (by linarith only [w499461])⟩
  have w510206 : B' < H' := by linarith only [w146623, hC₂]
  obtain ⟨N', w681756, w445833, w769186⟩ := w074167 w231329
  obtain ⟨G, A, hG, hsum, hω, hA, w941003, w318764⟩ :=
    w531390 g u hs' w031107 w510206 w681756 w445833 w769186 hint' w042436 w382363 (w858106 L' w795580)
  rw [← w508491] at hA w318764
  have w590718 : ∀ {X h n : ℝ}, X ≤ C * T → 0 < n → h ≤ n * X → h / n ≤ C * T := by
    intro X h n hX hn hh
    rw [div_le_iff₀ hn]
    calc h ≤ n * X := hh
      _ ≤ n * (C * T) := mul_le_mul_of_nonneg_left hX hn.le
      _ = C * T * n := by ring
  have w268901 : (0 : ℝ) < finrank ℚ L := by linarith only [w555278]
  have w158861 : (0 : ℝ) < finrank ℚ L' := by linarith only [w615382]
  have w817254 : 2 * H + CP + 1 ≤ C * T := by
    have a1 : (P + 1) * 1 ≤ (P + 1) * T := mul_le_mul_of_nonneg_left w857782 (by linarith only [hP0])
    have a2 : (2 * C₁ + P + 1) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right w056776 (by linarith only [w857782])
    rw [w736681]; linarith only [a1, a2, w670607]
  subst w657862
  refine ⟨⟨(θ' : L') / N, (θ : L) / N, s₀ / N, G, A⟩,
    ⟨w391166, w510627, div_ne_zero hs₀ w188591, hG, hsum⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun φ => (w456607 φ).trans (Real.exp_le_exp.mpr (by
      linarith only [w541847, w436390, w619659, w321516, w670607, w875584, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [w541847, w436390, w619659, w321516, w670607, w875584, hB0])) (w330092 φ ψ h)
  · exact fun φ => (w775860 φ).trans (Real.exp_le_exp.mpr (by
      linarith only [w541847, w436390, w619659, w321516, w670607, w875584, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [w541847, w436390, w619659, w321516, w670607, w875584, hB0])) (w376470 φ ψ h)
  · intro φ
    obtain ⟨⟨a, ha⟩, w573381⟩ := hxb φ
    refine ⟨⟨a, le_trans (Real.exp_le_exp.mpr (by
        linarith only [w541847, w436390, w619659, w321516, w670607, w875584, hB0])) ha⟩,
      fun v => (w573381 v).trans (Real.exp_le_exp.mpr (by
          linarith only [w541847, w436390, w619659, w321516, w670607, w875584, hB0]))⟩
  · intro φ
    obtain ⟨⟨f, hf⟩, w573381⟩ := hω φ
    refine ⟨⟨f, le_trans (Real.exp_le_exp.mpr (by
        linarith only [w541847, w436390, w619659, w321516, w670607, w875584, hB0])) hf⟩,
      fun f => (w573381 f).trans (Real.exp_le_exp.mpr (by
          linarith only [w541847, w436390, w619659, w321516, w670607, w875584, hB0]))⟩
  · exact fun φ f => (hA φ f).trans (Real.exp_le_exp.mpr (by
      linarith only [w541847, w436390, w619659, w321516, w670607, w875584, hB0]))
  · exact w590718 w817254 w158861 w153719
  · exact w590718 w817254 w268901 w353587
  · intro v
    rw [w108521]
    refine w590718 ?_ w158861 (hxh v)
    have a1 : (w632472 + w352017) * 1 ≤ (w632472 + w352017) * T :=
      mul_le_mul_of_nonneg_left w857782 (by linarith only [w875584, w537358])
    have a2 : (w632472 + w352017 + 2 * w352017 * C₁) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right w541539 (by linarith only [w857782])
    rw [w736681]; linarith only [a1, a2, w401854]
  · refine w590718 ?_ w158861 w941003
    have a1 : (B' + 1 + 2 * k + w351293) * 1 ≤ (B' + 1 + 2 * k + w351293) * T :=
      mul_le_mul_of_nonneg_left w857782 (by linarith only [w031107, w532320, w814089])
    have a2 : (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + w351293) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right w868705 (by linarith only [w857782])
    rw [w736681, w155154]; linarith only [a1, a2]
  · intro f
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝒞.Φ := Nat.cast_nonneg _
    have w747348 : (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * (B' + 1) ≤
        (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * ((B' + 1) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [w031107]) w857782)
        (by positivity)
    have w583709 : (finrank ℚ L' : ℝ) * (B' + 2) ≤ finrank ℚ L' * ((B' + 2) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [w031107]) w857782)
        (by positivity)
    have w462446 : Δ * T ≤ finrank ℚ L' * (Δ * T) := by
      have : 0 ≤ Δ * T := mul_nonneg w647932 (by linarith only [w857782])
      exact le_mul_of_one_le_left this w615382
    have w660186 : (Fintype.card 𝒞.Φ : ℝ) * (finrank ℚ L' * (2 * H' + B' + 1)) +
        Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2) ≤
        finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) := by
      rw [w155154]; linarith only [w747348, w583709, w462446, w783252]
    refine w590718 (X := Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) ?_ w158861 ?_
    · exact mul_le_mul_of_nonneg_right hCA (by linarith only [w857782])
    · calc _ ≤ _ := w318764 f
        _ ≤ Z * (finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T)) :=
          mul_le_mul_of_nonneg_left w660186 w019127
        _ = _ := by ring

end w439130.w611278
