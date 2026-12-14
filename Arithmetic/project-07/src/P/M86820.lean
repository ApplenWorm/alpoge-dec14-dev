module
public import P.M96549
public import P.M52198
public import P.M67034
public import P.M87176
public import P.M38674
public import P.M92674
public import P.M18317
public import P.M92237

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private lemma w277442 (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : w891620 g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have w588651 := congrArg Complex.im h0
    have w795422 := congrArg Complex.re h0
    simp at w588651 w795422
    have hc : g 1 0 = 0 := by
      rcases w588651 with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using w795422
    have w557112 := g.2
    rw [Matrix.det_fin_two] at w557112
    simp [hc, hd] at w557112
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma w094877 {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : w891620 X τ σ)
    (hY : w891620 Y σ ρ) : w891620 (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma w115304 (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : w891620 A τ τ) : w891620 (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  w094877 (w094877 (w277442 g⁻¹ (inv_smul_smul g τ)) h) (w277442 g rfl)

private lemma w111848 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ σ : ℍ} (h : w891620 X τ σ) {k : ℤ}
    (hk : 0 < k) : w891620 (k • X) τ σ := by
  refine ⟨by rw [Matrix.det_smul, Fintype.card_fin]; exact mul_pos (pow_pos hk 2) h.1, ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  linear_combination (k : ℂ) * h.2

variable {F : Type} [Field F] [NumberField F]

private lemma w183794 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : w698702 v x = 0) : v.valuation F x = 1 := by
  unfold w698702 at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma w768464 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : v.valuation F x ≤ 1) : 0 ≤ w698702 v x := by
  unfold w698702
  rcases eq_or_ne (v.valuation F x) 0 with h0 | h0
  · rw [h0, WithZero.log_zero]; simp
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

private lemma w505965 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) {x : K} (h : w698702 q x = 0) :
    w698702 w (algebraMap K L x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w698702]
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  unfold w698702
  rw [← HeightOneSpectrum.valuation_liesOver L q w x, w183794 hx h, one_pow,
    WithZero.log_one, neg_zero]

private lemma w234417 {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ w' : HeightOneSpectrum (𝓞 M), w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal := by
  obtain ⟨⟨Q, hQp, hQl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
  exact ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, hQl.over.symm⟩

private lemma w174183 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] (q : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ ϖ : K, w698702 q ϖ = 1 ∧ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
  obtain ⟨u, hu⟩ := q.intValuation_exists_uniformizer
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have w573381 : q.valuation K (algebraMap (𝓞 K) K u) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hu]
  refine ⟨algebraMap (𝓞 K) K u, by simp [w698702, w573381], ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w, w573381]
  have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

end Helpers

open Classical in
theorem w793799 (hT : w434199) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, w266749 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (w150613 : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (w356582 : 5 ≤ l) (w159769 : l ≠ p)
    (w491648 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l)
    (hj : ∀ i, (w420111 (W i) = 0 ∧ l % 3 = 1) ∨ (w420111 (W i) = 1728 ∧ l % 4 = 1) ∨
      (w420111 (W i) ≠ 0 ∧ w420111 (W i) ≠ 1728 ∧ w698702 q (w420111 (W i)) = 0 ∧ w698702 q (w420111 (W i) - 1728) = 0))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w509122 : ∃ i, w420111 (W i) = 0 ∨ w420111 (W i) = 1728) (σ : L ≃ₐ[K] L) (hσ : w476782 l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (w353262 : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    w093904 p A N ρ (algebraMap K L (w420111 (W 0))) (algebraMap K L (w420111 (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  set K₀ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ with w542369
  have w308160 : (0 : ℝ) < 3 * l := by have := hl.pos; positivity
  have hK₀ : 1 ≤ K₀ := Nat.le_floor (by rw [Nat.cast_one, one_le_div w308160]; exact w491648.le)
  have w774950 : ψ.det ≠ 0 := hψ ▸ ht
  have w839087 : ∀ i, (w420111 (W i) = 0 ∨ w420111 (W i) = 1728) →
      (w420111 (W i) = 0 ∧ l % 3 = 1) ∨ (w420111 (W i) = 1728 ∧ l % 4 = 1) := fun i hi => by
    rcases hj i with h | h | h
    exacts [Or.inl h, Or.inr h, (hi.elim h.1 h.2.1).elim]
  have w439445 : ∀ i, ¬ (w420111 (W i) = 0 ∨ w420111 (W i) = 1728) →
      w420111 (W i) ≠ 0 ∧ w420111 (W i) ≠ 1728 ∧ w698702 q (w420111 (W i)) = 0 ∧
        w698702 q (w420111 (W i) - 1728) = 0 := fun i hi => by
    rcases hj i with h | h | h
    exacts [(hi (Or.inl h.1)).elim, (hi (Or.inr h.1)).elim, h]
  have hint : ∀ i, 0 ≤ w698702 w (algebraMap K L (w420111 (W i))) := fun i => by
    by_cases hi : w420111 (W i) = 0 ∨ w420111 (W i) = 1728
    · refine w768464 ?_
      rcases hi with h | h
      · rw [h, map_zero, map_zero]; exact zero_le_one
      · rw [h, map_ofNat, show (1728 : L) = algebraMap (𝓞 L) L 1728 from (map_ofNat _ 1728).symm]
        exact w.valuation_le_one _
    · exact (w505965 q w hw (w439445 i hi).2.2.1).ge
  have hFs : ∀ i, (w420111 (W i) = 0 ∨ w420111 (W i) = 1728) → ∃ A' : Matrix (Fin 2) (Fin 2) ℤ,
      A'.det = l ∧ w891620 A' (τ i) (τ i) ∧ A'.map ((↑) : ℤ → ZMod p) = M i := fun i hi =>
    w706153 hT ι p hp (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) l hl
      w356582 w159769 q hq w hw (w839087 i hi) σ hσ (M i) (hM i)
  have key : (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ w698702 w ρ := by
    have w017495 : ∀ k : ℕ, k ≤ K₀ → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) := fun k hk =>
      (Nat.cast_le.2 hk).trans (Nat.floor_le (by positivity))
    have w836756 : ∀ X₀ : Matrix (Fin 2) (Fin 2) ℤ, w891620 X₀ (τ 0) (τ 1) →
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → w109447 ψ ((k : ℤ) • X₀)) →
          False := by
      intro X₀ w640087 w619434
      set S := (Finset.Icc 1 K₀).image (fun k : ℕ => (k : ℤ) • X₀) with hS
      have w966046 : X₀ ≠ 0 := by
        rintro rfl
        have := w640087.1
        simp at this
      have hmem : ∀ X ∈ S, w109447 ψ X ∧ w891620 X (τ 0) (τ 1) ∧ -X ∉ S := by
        intro X hX
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
        obtain ⟨w578897, w966832⟩ := Finset.mem_Icc.1 hk
        refine ⟨w619434 k w578897 (w017495 k w966832), w111848 w640087 (by omega), fun hneg => ?_⟩
        obtain ⟨k', hk', w258740⟩ := Finset.mem_image.1 hneg
        have h1 := (Finset.mem_Icc.1 hk').1
        have h2 : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, w258740, neg_add_cancel]
        rcases smul_eq_zero.1 h2 with h | h
        · omega
        · exact w966046 h
      obtain ⟨C, δ, hδ, hbound⟩ := hR.order ψ (τ 0) (τ 1) S hψ hmem
      have hcard : 0 < S.card :=
        Finset.card_pos.2 ⟨X₀, Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hK₀⟩, by simp⟩⟩
      have h0 := hbound (τ 0) (τ 1) 0 hδ (by simp) (by simp)
      rw [zero_pow (Nat.mul_pos hR.pos.1 hcard).ne', mul_zero, norm_le_zero_iff, ← hρ] at h0
      exact w150613 (ι.injective (by rw [h0, map_zero]))
    have hfin : ∀ i s g : Fin 2, i ≠ s → s ≠ g → i = g := by decide
    have w522396 : ∀ s g : Fin 2, s ≠ g → (w420111 (W s) = 0 ∨ w420111 (W s) = 1728) →
        ¬ (w420111 (W g) = 0 ∨ w420111 (W g) = 1728) →
          (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ w698702 w ρ := by
      intro s g hsg hs hg
      have hgen := w439445 g hg
      obtain ⟨As, hAs, w112642, w843232⟩ := hFs s hs
      obtain ⟨Mf, _, _, _, ιM, w976501, hζ, w672386⟩ := w248295 hT ι p l hl
      obtain ⟨w', hw'⟩ := w234417 (M := Mf) w
      obtain ⟨ϖ, hϖ, w717177⟩ := w174183 q w hw w' hw'
      obtain ⟨τ₁, A₁, j₀, hA₁, w378506, w095346, w337904⟩ := w608637 hT ι l hl w356582 ιM w976501
        (fun τ₀ A hA h => (w672386 τ₀ A hA h).1) q hq w hw w' hw' ϖ hϖ (w420111 (W g))
        (Or.inr (Or.inr ⟨hgen.2.2.1, hgen.2.2.2⟩))
      have w371230 : w'.valuation Mf (algebraMap L Mf (algebraMap K L (w420111 (W g))) - j₀) < 1 := by
        have h2 := w337904.trans_lt w717177
        rwa [map_pow, pow_lt_one_iff two_ne_zero] at h2
      have w602861 : q.valuation K (w420111 (W g)) ≤ 1 :=
        (w183794 hgen.1 hgen.2.2.1).le
      obtain ⟨g', w159470⟩ := w619366 hT ι p (W g) (e g) (he g) (τ g) (hτ g) (hΔ g) l hl w356582 w159769
        ιM w976501 hζ (fun τ₀ A hA h => (w672386 τ₀ A hA h).2) q hq w hw w' hw' w602861 τ₁ A₁ hA₁ w378506 j₀ w095346
        w371230
      have hA₂ : (g'.1 * (A₁ * (g'⁻¹).1)).det = l := by
        rw [Matrix.det_mul, Matrix.det_mul, hA₁, Matrix.SpecialLinearGroup.det_coe,
          Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
      have w370255 := w115304 g' w378506
      have w175550 : ιM j₀ = w949631 (g' • τ₁) := by rw [w340991, w095346]
      obtain ⟨w822690, w817546, w530517, w802250⟩ := w682750 hT ι p hp (W g) (e g) (he g)
        (τ g) (hτ g) (hΔ g) l hl w356582 w159769 ιM w976501 q hq w hw w' hw' hgen σ hσ (M g) (hM g) (g' • τ₁) _
        hA₂ w370255 j₀ w175550 w371230 w159470
      obtain ⟨τ₀, w509404, w792221⟩ : ∃ τ₀ : Fin 2 → ℍ, τ₀ s = τ s ∧ τ₀ g = g' • τ₁ :=
        ⟨fun i => if i = s then τ s else g' • τ₁, by simp, by simp [Ne.symm hsg]⟩
      obtain ⟨B, hB⟩ : ∃ B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ, ∀ i, (B i).det = l ∧
          w891620 (B i) (τ₀ i) (τ₀ i) ∧ (B i).map ((↑) : ℤ → ZMod p) = M i := by
        refine ⟨fun i => if i = s then As else w822690, fun i => ?_⟩
        by_cases hi : i = s
        · subst hi
          simp only [↓reduceIte, w509404]
          exact ⟨hAs, w112642, w843232⟩
        · have hig := hfin i s g hi hsg
          simp only [hi, ↓reduceIte]
          rw [hig, w792221]
          exact ⟨w817546, w530517, w802250⟩
      have hint' : ψ * (B 0).map ((↑) : ℤ → ZMod p) = (B 1).map ((↑) : ℤ → ZMod p) * ψ := by
        rw [(hB 0).2.2, (hB 1).2.2]
        rcases w353262 with h | ⟨hW, -⟩
        · exact h
        · exfalso
          have w476156 : ∀ i, W i = W 0 := by
            intro i
            fin_cases i
            exacts [rfl, hW.symm]
          have w390547 : W s = W g := (w476156 s).trans (w476156 g).symm
          exact hg (w390547 ▸ hs)
      obtain ⟨X₀, w640087, w619434⟩ := w319191 hT p l hl w491648 (τ₀ 0) (τ₀ 1) (B 0) (B 1)
        (hB 0).1 (hB 1).1 (hB 0).2.1 (hB 1).2.1 ψ w774950 (Or.inl hint')
      have w352057 : w891620 (g'.1 * (A₁ * (g'⁻¹).1)) (τ₀ g) (τ₀ g) := by rw [w792221]; exact w370255
      have w037790 : ιM j₀ = w949631 (τ₀ g) := by rw [w792221]; exact w175550
      have w350137 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : Mf,
          ιM x = w258430 k p * w709496 k p v (τ₀ g) ∧
          w'.valuation Mf (algebraMap L Mf (w520342 k p (W g) (e g v)) - x) < 1 := by
        rw [w792221]; exact w159470
      exact w374500 hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ w150613 l hl w356582 w159769 ιM
        w976501 hζ w672386 q hq w hw w' hw' ϖ hϖ s g hsg hs τ₀ w509404 _ hA₂ w352057 j₀ w037790 w350137 X₀ w640087 K₀
        (fun k w578897 w966832 => w619434 k w578897 (w017495 k w966832)) hgen w337904
    by_cases h0 : w420111 (W 0) = 0 ∨ w420111 (W 0) = 1728 <;>
      by_cases h1 : w420111 (W 1) = 0 ∨ w420111 (W 1) = 1728
    ·
      exfalso
      obtain ⟨w160042, w671926, w901810, w249613⟩ := hFs 0 h0
      obtain ⟨A1, hA1, w111611, w239986⟩ := hFs 1 h1
      obtain ⟨X₀, w640087, w619434⟩ : ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, w891620 X₀ (τ 0) (τ 1) ∧
          ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → w109447 ψ ((k : ℤ) • X₀) := by
        rcases w353262 with h | ⟨-, w487007, -, a, c, J, w181546, hJt, w632629, w112325⟩
        · exact w319191 hT p l hl w491648 (τ 0) (τ 1) w160042 A1 w671926 hA1 w901810 w111611 ψ w774950
            (Or.inl (by rw [w249613, w239986]; exact h))
        · exact w319191 hT p l hl w491648 (τ 0) (τ 1) w160042 w160042 w671926 w671926 w901810 (w487007 ▸ w901810) ψ w774950
            (Or.inr ⟨w487007, rfl, a, c, J, w181546, hJt, w632629, by rw [w249613]; exact w112325⟩)
      exact w836756 X₀ w640087 w619434
    · exact w522396 0 1 (by decide) h0 h1
    · exact w522396 1 0 (by decide) h1 h0
    · exfalso
      obtain ⟨i, hi⟩ := w509122
      fin_cases i
      exacts [h0 hi, h1 hi]
  unfold w093904 w642484
  rw [min_eq_left (by exact_mod_cast hint 0), min_eq_left (by exact_mod_cast hint 1)]
  calc (A / p : ℝ) * (0 + 0) + N * (K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6)
      = N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6 := by ring
    _ ≤ w698702 w ρ := key

end w387988
