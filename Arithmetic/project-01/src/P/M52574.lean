module
public import P.M00268
public import P.M50812

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Height Module Polynomial

private lemma w938734 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]

private lemma w143758 {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have w619250 : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← w619250, w439130.v447140.v804606.w659254, Real.log_pow]

private lemma w581094 {K : Type} [Field K] [NumberField K] {x : K}
    (hx : x ≠ 0) : Real.log |(Algebra.norm ℚ x : ℝ)| ≤ logHeight₁ x := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, NumberField.logHeight₁_eq,
    Real.log_prod (fun w _ => pow_ne_zero _ ((_root_.map_ne_zero _).mpr hx))]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun w _ => ?_) hfin
  rw [Real.log_pow, Real.posLog_apply]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)

private lemma w325369 {m : ℤ} (hm : m ≠ 0) :
    logHeight₁ (m : ℚ) = Real.log |(m : ℝ)| := by
  rw [Rat.logHeight₁_eq_log_max]
  have h1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  simp only [Rat.num_intCast, Rat.den_intCast, max_eq_left h1]
  rw [Nat.cast_natAbs, Int.cast_abs]

private lemma w335062 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight₁ (Algebra.norm ℚ x) ≤ (2 * finrank ℚ K + 1) * logHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [logHeight₁_zero]
  obtain ⟨n, hn, hnle, hint⟩ := exists_nat_le_mulHeight₁ x
  have : NeZero n := ⟨hn⟩
  set N := finrank ℚ K
  set q := Algebra.norm ℚ x with w072005
  have hq : q ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  let w114528 : 𝓞 K := ⟨(n : K) * x, hint⟩
  set m := Algebra.norm ℤ w114528
  have hm : (m : ℚ) = (n : ℚ) ^ N * q := by
    have h1 : ((Algebra.norm ℤ w114528 : ℤ) : ℚ) = Algebra.norm ℚ ((n : K) * x) :=
      Algebra.coe_norm_int w114528
    rw [h1, map_mul, show (n : K) = algebraMap ℚ K (n : ℚ) by simp, Algebra.norm_algebraMap]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hm
    exact hq ((mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hn)))
  have hsplit : q = ((n : ℚ) ^ N)⁻¹ * (m : ℚ) := by
    rw [hm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hn)), one_mul]
  have w944736 : |(m : ℝ)| = (n : ℝ) ^ N * |(q : ℝ)| := by
    have : (m : ℝ) = (n : ℝ) ^ N * (q : ℝ) := by exact_mod_cast hm
    rw [this, abs_mul, abs_of_pos (pow_pos hnpos _)]
  have w255358 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have w496657 : Real.log |(m : ℝ)| = N * Real.log n + Real.log |(q : ℝ)| := by
    rw [w944736, Real.log_mul (pow_ne_zero _ hnpos.ne') (abs_ne_zero.mpr w255358), Real.log_pow]
  have w555781 : Real.log n ≤ logHeight₁ x :=
    Real.log_le_log hnpos hnle
  have hq' : Real.log |(q : ℝ)| ≤ logHeight₁ x := w581094 hx
  have h0 : 0 ≤ logHeight₁ x := zero_le_logHeight₁ x
  calc logHeight₁ q ≤ logHeight₁ (((n : ℚ) ^ N)⁻¹) + logHeight₁ (m : ℚ) := by
        rw [hsplit]; exact logHeight₁_mul_le _ _
    _ = N * Real.log n + (N * Real.log n + Real.log |(q : ℝ)|) := by
        rw [logHeight₁_inv, logHeight₁_pow, Rat.logHeight₁_natCast, w325369 hm0, w496657]
    _ ≤ (2 * N + 1) * logHeight₁ x := by
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left w555781 hN]

private def w273549 (d : ℕ) (C : ℝ) : ℝ :=
  (d + 1) * (d * (C + Real.log (d + 1)) + d) + d * Real.log (d + 1)

private lemma w354892 {K : Type} [Field K] [NumberField K] {d : ℕ}
    (hd : finrank ℚ K ≤ d) {C : ℝ} (hC : 0 ≤ C) (θ : K)
    (hcoeff : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ C * (logHeight₁ θ + 1)) :
    logHeight₁ (aeval θ (derivative (minpoly ℚ θ))) ≤
      w273549 d C * (logHeight₁ θ + 1) := by
  set p := minpoly ℚ θ
  set h := logHeight₁ θ
  have h0 : 0 ≤ h := zero_le_logHeight₁ θ
  have w795580 : p.natDegree ≤ d := (minpoly.natDegree_le θ).trans hd
  have w237745 : p.derivative.natDegree ≤ d := (natDegree_derivative_le p).trans (by omega)
  set s := Finset.range (p.derivative.natDegree + 1)
  have hs : s.card ≤ d + 1 := by simp only [s, Finset.card_range]; omega
  have hs1 : 1 ≤ s.card := by simp [s]
  have w502370 : 0 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
  have w931515 : Real.log s.card ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast hs1) (by exact_mod_cast hs)
  have hdR : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast hd
  have w220495 : ∀ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
    intro k hk
    have hk' : k ≤ d := by simp only [s, Finset.mem_range] at hk; omega
    have w942730 : (k : ℝ) ≤ d := by exact_mod_cast hk'
    have hc : logHeight₁ (p.derivative.coeff k) ≤ C * (h + 1) + Real.log (d + 1) := by
      rw [coeff_derivative]
      have w083233 : logHeight₁ ((k : ℚ) + 1) = Real.log ((k : ℝ) + 1) := by
        have := Rat.logHeight₁_natCast (k + 1)
        push_cast at this
        exact this
      calc logHeight₁ (p.coeff (k + 1) * ((k : ℚ) + 1))
          ≤ logHeight₁ (p.coeff (k + 1)) + logHeight₁ ((k : ℚ) + 1) := logHeight₁_mul_le _ _
        _ ≤ C * (h + 1) + Real.log (d + 1) := by
          rw [w083233]
          gcongr
          exact hcoeff _
    have hc0 : 0 ≤ logHeight₁ (p.derivative.coeff k) := zero_le_logHeight₁ _
    rw [Algebra.smul_def]
    calc logHeight₁ (algebraMap ℚ K (p.derivative.coeff k) * θ ^ k)
        ≤ logHeight₁ (algebraMap ℚ K (p.derivative.coeff k)) + logHeight₁ (θ ^ k) :=
          logHeight₁_mul_le _ _
      _ = finrank ℚ K * logHeight₁ (p.derivative.coeff k) + k * h := by
          rw [w143758, logHeight₁_pow]
      _ ≤ d * (C * (h + 1) + Real.log (d + 1)) + d * h := by
          gcongr
      _ ≤ (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
          have w579870 : (0 : ℝ) ≤ d := d.cast_nonneg
          nlinarith [mul_nonneg w579870 w502370, mul_nonneg (mul_nonneg w579870 w502370) h0]
  have hsum : ∑ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      s.card * ((d * (C + Real.log (d + 1)) + d) * (h + 1)) := by
    have := Finset.sum_le_card_nsmul s _ _ w220495
    simpa [nsmul_eq_mul] using this
  have hB0 : 0 ≤ (d * (C + Real.log (d + 1)) + d) * (h + 1) := by positivity
  calc logHeight₁ (aeval θ p.derivative)
      = logHeight₁ (∑ k ∈ s, p.derivative.coeff k • θ ^ k) := by rw [aeval_eq_sum_range]
    _ ≤ totalWeight K * Real.log s.card + ∑ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) :=
        logHeight₁_sum_le _ _
    _ ≤ d * Real.log (d + 1) + (d + 1) * ((d * (C + Real.log (d + 1)) + d) * (h + 1)) := by
        rw [totalWeight_eq_finrank]
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hB0)
    _ ≤ w273549 d C * (h + 1) := by
        unfold w273549
        have w579870 : (0 : ℝ) ≤ d := d.cast_nonneg
        nlinarith [mul_nonneg (mul_nonneg w579870 w502370) h0]

private lemma w171601 {F : Type} [Field F] [NumberField F] {x : F} {Q : ℝ}
    (hx : logHeight ![(1 : F), x] / finrank ℚ F ≤ Q) : logHeight₁ x ≤ finrank ℚ F * Q := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [w938734, div_le_iff₀ hF] at hx
  linarith

private lemma w137713 (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] :
    finrank ℚ L ≤ finrank ℚ L' ∧ finrank L L' ≤ finrank ℚ L' := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have w550119 : 0 < finrank ℚ L := Module.finrank_pos
  have w967578 : 0 < finrank L L' := Module.finrank_pos
  rw [← Module.finrank_mul_finrank ℚ L L']
  exact ⟨Nat.le_mul_of_pos_right _ w967578, Nat.le_mul_of_pos_left _ w550119⟩

private lemma w290222 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    (finrank L L' : ℝ) * logHeight₁ x ≤ d * Q := by
  have w610238 : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  calc (finrank L L' : ℝ) * logHeight₁ x ≤ finrank L L' * (finrank ℚ L * Q) := by
        gcongr; exact w171601 hx
    _ = finrank ℚ L' * Q := by rw [← w610238]; ring
    _ ≤ d * Q := by gcongr

private lemma w669939 {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {g a d : ℕ} {C Q : ℝ} (hd : finrank ℚ L' ≤ d)
    (hQ : 0 ≤ Q) (E : w950109 𝒞 L L') {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hE : E.v806643 g t y)
    (w125360 : logHeight ![(1 : L), E.w456816] / finrank ℚ L ≤ Q)
    (hG : logHeight ![(1 : L'), E.G] / finrank ℚ L' ≤ Q)
    (hcoeff : ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ E.w456816).coeff k] ≤
      C * (logHeight ![(1 : L), E.w456816] + 1)) :
    E.w354676 g a ≠ 0 ∧ logHeight₁ (E.w354676 g a) ≤
      g * a * ((2 * d + 1) *
        (w273549 d (max C 0) * d * (Q + 1) + d * Q)) := by
  set B := w273549 d (max C 0)
  obtain ⟨w718289, hrd⟩ := w137713 L L'
  have hB0 : 0 ≤ B := by
    have := le_max_right C 0
    have w502370 : 0 ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    simp only [B, w273549]
    positivity
  have w221627 : ∀ k, logHeight₁ ((minpoly ℚ E.w456816).coeff k) ≤
      max C 0 * (logHeight₁ E.w456816 + 1) := by
    intro k
    have h1 := hcoeff k
    rw [w938734, w938734] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [zero_le_logHeight₁ E.w456816]))
  have hc := w354892 (w718289.trans hd) (le_max_right _ _) E.w456816 w221627
  set c := aeval E.w456816 (derivative (minpoly ℚ E.w456816)) with w839225
  have hc0 : c ≠ 0 := (Algebra.IsSeparable.isSeparable ℚ E.w456816).aeval_derivative_ne_zero
    (minpoly.aeval ℚ E.w456816)
  have w034449 : algebraMap L L' c * E.G ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hc0) hE.2.2.2.1
  refine ⟨pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr w034449), ?_⟩
  unfold w950109.w354676
  rw [← w839225, logHeight₁_pow]
  have hnorm := w335062 (algebraMap L L' c * E.G)
  have hmul := logHeight₁_mul_le (algebraMap L L' c) E.G
  rw [w143758] at hmul
  have w610238 : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  have w053903 : (finrank L L' : ℝ) ≤ d := by exact_mod_cast hrd.trans hd
  have w266023 := w171601 w125360
  have hrc : (finrank L L' : ℝ) * logHeight₁ c ≤ B * d * (Q + 1) := by
    calc (finrank L L' : ℝ) * logHeight₁ c
        ≤ finrank L L' * (B * (finrank ℚ L * Q + 1)) := by
          gcongr
          exact hc.trans (by gcongr)
      _ = B * (finrank ℚ L' * Q + finrank L L') := by rw [← w610238]; ring
      _ ≤ B * (d * Q + d) := by gcongr
      _ = B * d * (Q + 1) := by ring
  have w779249 : logHeight₁ E.G ≤ d * Q := (w171601 hG).trans (by gcongr)
  have hinner : logHeight₁ (algebraMap L L' c * E.G) ≤ B * d * (Q + 1) + d * Q := by linarith
  have w747185 : logHeight₁ (Algebra.norm ℚ (algebraMap L L' c * E.G)) ≤
      (2 * d + 1) * (B * d * (Q + 1) + d * Q) :=
    hnorm.trans (mul_le_mul (by linarith) hinner (zero_le_logHeight₁ _) (by positivity))
  push_cast
  exact mul_le_mul_of_nonneg_left w747185 (by positivity)

private lemma w466396 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx0 : x ≠ 0) (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    Algebra.norm ℚ (algebraMap L L' x) ≠ 0 ∧
      logHeight₁ (Algebra.norm ℚ (algebraMap L L' x)) ≤ (2 * d + 1) * (d * Q) := by
  refine ⟨Algebra.norm_ne_zero_iff.mpr ((_root_.map_ne_zero _).mpr hx0), ?_⟩
  have h1 := w335062 (algebraMap L L' x)
  rw [w143758] at h1
  have h3 := w290222 hd hQ hx
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  exact h1.trans (mul_le_mul (by linarith) h3 (by positivity) (by positivity))

private lemma w979981 {w : ℤ} {a e g k : ℕ} (hw : w = a * ((e : ℤ) - g * k) + 1) :
    (((-w).toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 ∧ ((w.toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 := by
  have h1 : (0 : ℤ) ≤ a * (g * k) := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  have hu : (((-w).toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  have w573381 : ((w.toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  exact ⟨by exact_mod_cast hu, by exact_mod_cast w573381⟩

private lemma w548874 {a a' g e k d B Q T w084172 u v : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hg : 0 ≤ g) (he : 0 ≤ e) (hk : 0 ≤ k) (hQ : 0 ≤ Q)
    (w404670 : 0 ≤ T) (hT : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1)) (w798714 : 0 ≤ w084172)
    (w836084 : w084172 ≤ (2 * d + 1) * d * (Q + 1)) (hu : u ≤ a * (e + g * k) + 1)
    (w573381 : v ≤ a * (e + g * k) + 1) :
    (a' * Q + g * a * T + u * w084172) + (a' * Q + g * a * T + v * w084172) ≤
      (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
        ((a + a' + 1) * (Q + 1)) := by
  set S := a + a' + 1 with hS
  have hS0 : 0 ≤ S := by positivity
  have w038255 : a' * Q ≤ S * (Q + 1) :=
    mul_le_mul (by linarith) (by linarith) hQ hS0
  have w342257 : g * a * T ≤ g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1)) := by
    calc g * a * T ≤ g * S * ((2 * d + 1) * (B * d + d) * (Q + 1)) := by
          gcongr; linarith
      _ = _ := by ring
  have hW : a * (e + g * k) + 1 ≤ (e + g * k + 1) * S := by
    rw [hS]; nlinarith [mul_nonneg ha' (add_nonneg he (mul_nonneg hg hk))]
  have hu' : u ≤ (e + g * k + 1) * S := hu.trans hW
  have hv' : v ≤ (e + g * k + 1) * S := w573381.trans hW
  have hu0 : u * w084172 ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hu' w836084 w798714 (by positivity)
  have w961853 : v * w084172 ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hv' w836084 w798714 (by positivity)
  have : (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
      (S * (Q + 1)) = 2 * (S * (Q + 1)) + 2 * (g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1))) +
      2 * ((e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1))) := by ring
  rw [this]
  linarith


private lemma w368225 {𝒞 : Cone} {g e d : ℕ} {K C₀ w688233 : ℝ} {a₀ : 𝒞.θ} {α : 𝒞.A}
    (w742565 : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ θ : L,
      IntermediateField.adjoin ℚ {θ} = ⊤ →
      ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ w688233 * (logHeight ![(1 : L), θ] + 1))
    (a a' : ℕ) {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} {D w557457 : w950109 𝒞 L L'} {n w253057 : ℤ}
    (w926297 : 𝒞.w846342 d K a₀ α t y) (hV : D.v806643 g t y) (w361248 : w557457.v806643 g t y)
    (w125360 : logHeight ![(1 : L), D.w456816] / finrank ℚ L ≤ C₀ * (w256841 t + 1))
    (w056706 : logHeight ![(1 : L), w557457.w456816] / finrank ℚ L ≤ C₀ * (w256841 t + 1))
    (hG : logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (w256841 t + 1))
    (w707638 : logHeight ![(1 : L'), w557457.G] / finrank ℚ L' ≤ C₀ * (w256841 t + 1))
    (w605702 : logHeight ![(1 : L), w557457.s / D.s] / finrank ℚ L ≤ C₀ * (w256841 t + 1))
    (hn : 0 < n) (hnS : 0 < w253057) (w555781 : Real.log n ≤ C₀ * (w256841 t + 1))
    (w858112 : Real.log w253057 ≤ C₀ * (w256841 t + 1)) :
    w467481 D w557457 n w253057 g e a a' ≠ 0 ∧
      logHeight₁ (w467481 D w557457 n w253057 g e a a') ≤
        (2 + 2 * g * ((2 * d + 1) * (w273549 d (max w688233 0) * d + d)) +
          2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d))) * (max C₀ 0 + 1) * (a + a' + 1) *
          (w256841 t + 1) := by
  have hd : finrank ℚ L' ≤ d := w926297.1
  have w718289 : finrank ℚ L ≤ d := (w137713 L L').1.trans hd
  have w579870 : (0 : ℝ) ≤ d := d.cast_nonneg
  have w513829 : 0 ≤ w256841 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have w873926 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w307765 : 0 ≤ C₀ * (w256841 t + 1) := le_trans (div_nonneg (logHeight_nonneg _) w873926.le) w125360
  obtain ⟨hP0, w627885⟩ := w669939 (a := a) hd w307765 D hV w125360 hG
    (w742565 L w718289 D.w456816 hV.2.1)
  obtain ⟨w579143, w134414⟩ := w669939 (a := a) hd w307765 w557457 w361248 w056706 w707638
    (w742565 L w718289 w557457.w456816 w361248.2.1)
  obtain ⟨w437587, hΛ⟩ := w466396 (L' := L') hd w307765
    (div_ne_zero w361248.2.2.1 hV.2.2.1) w605702
  obtain ⟨hu, w573381⟩ := w979981 (w := w546809 (𝒞 := 𝒞) g e a) (k := 𝒞.k₁) rfl
  have w998374 : logHeight₁ (n : ℚ) ≤ C₀ * (w256841 t + 1) := by
    rw [w325369 hn.ne', abs_of_pos (by exact_mod_cast hn)]; exact w555781
  have w187895 : logHeight₁ (w253057 : ℚ) ≤ C₀ * (w256841 t + 1) := by
    rw [w325369 hnS.ne', abs_of_pos (by exact_mod_cast hnS)]; exact w858112
  generalize hB : w273549 d (max w688233 0) = B at w627885 w134414 ⊢
  have hB0 : 0 ≤ B := by
    rw [← hB]
    have := le_max_right w688233 0
    have w502370 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
    unfold w273549
    positivity
  generalize hQ : C₀ * (w256841 t + 1) = Q at w307765 w627885 w134414 hΛ w998374 w187895
  generalize w208877 : Algebra.norm ℚ (algebraMap L L' (w557457.s / D.s)) = Λ at w437587 hΛ
  have w836095 : w467481 D w557457 n w253057 g e a a' =
      (n : ℚ) ^ a' * D.w354676 g a * Λ ^ (-(w546809 (𝒞 := 𝒞) g e a)).toNat /
        ((w253057 : ℚ) ^ a' * w557457.w354676 g a * Λ ^ (w546809 (𝒞 := 𝒞) g e a).toNat) := by
    rw [← w208877]; rfl
  generalize D.w354676 g a = P at hP0 w627885 w836095
  generalize w557457.w354676 g a = w418758 at w579143 w134414 w836095
  generalize (-(w546809 (𝒞 := 𝒞) g e a)).toNat = u at hu w836095
  generalize (w546809 (𝒞 := 𝒞) g e a).toNat = v at w573381 w836095
  rw [w836095]
  have w143865 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have w483175 : (w253057 : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ w143865) hP0) (pow_ne_zero _ w437587))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ w483175) w579143) (pow_ne_zero _ w437587)), ?_⟩
  set T : ℝ := (2 * d + 1) * (B * d * (Q + 1) + d * Q) with hT
  set w084172 : ℝ := (2 * d + 1) * (d * Q) with w836084
  have w998640 : ∀ (m : ℤ) (R : ℚ) (j : ℕ), logHeight₁ (m : ℚ) ≤ Q → logHeight₁ R ≤ g * a * T →
      logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j) ≤ a' * Q + g * a * T + j * w084172 := by
    intro m R j hm hR
    calc logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j)
        ≤ logHeight₁ ((m : ℚ) ^ a' * R) + logHeight₁ (Λ ^ j) := logHeight₁_mul_le _ _
      _ ≤ logHeight₁ ((m : ℚ) ^ a') + logHeight₁ R + logHeight₁ (Λ ^ j) := by
          gcongr; exact logHeight₁_mul_le _ _
      _ = a' * logHeight₁ (m : ℚ) + logHeight₁ R + j * logHeight₁ Λ := by
          rw [logHeight₁_pow, logHeight₁_pow]
      _ ≤ a' * Q + g * a * T + j * w084172 := by gcongr
  have hnum := w998640 n P u w998374 w627885
  have hden := w998640 w253057 w418758 v w187895 w134414
  have w404670 : 0 ≤ T := by positivity
  have w789912 : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1) := by
    have h1 : (d : ℝ) * Q ≤ d * (Q + 1) := mul_le_mul_of_nonneg_left (by linarith) w579870
    have : B * d * (Q + 1) + d * Q ≤ (B * d + d) * (Q + 1) := by
      calc B * d * (Q + 1) + d * Q ≤ B * d * (Q + 1) + d * (Q + 1) := by linarith only [h1]
        _ = _ := by ring
    calc T ≤ (2 * d + 1) * ((B * d + d) * (Q + 1)) := by rw [hT]; gcongr
      _ = _ := by ring
  have w097227 : w084172 ≤ (2 * d + 1) * d * (Q + 1) := by
    calc w084172 ≤ (2 * d + 1) * (d * (Q + 1)) := by rw [w836084]; gcongr; linarith
      _ = _ := by ring
  have w382736 := w548874 (a := a) (a' := a') (g := g) (e := e) (k := 𝒞.k₁) (d := d)
    (u := u) (v := v) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) w307765 w404670 w789912 (by positivity) w097227 hu w573381
  have w146387 : Q + 1 ≤ (max C₀ 0 + 1) * (w256841 t + 1) := by
    have : C₀ * (w256841 t + 1) ≤ max C₀ 0 * (w256841 t + 1) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have hM1 : 1 ≤ w256841 t + 1 := by linarith
    rw [← hQ]
    linarith only [this, hM1]
  have w336326 : 0 ≤ 2 + 2 * (g : ℝ) * ((2 * d + 1) * (B * d + d)) +
      2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d)) := by positivity
  rw [div_eq_mul_inv]
  calc _ ≤ logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) +
        logHeight₁ (((w253057 : ℚ) ^ a' * w418758 * Λ ^ v)⁻¹) := logHeight₁_mul_le _ _
    _ = logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) + logHeight₁ ((w253057 : ℚ) ^ a' * w418758 * Λ ^ v) := by
        rw [logHeight₁_inv]
    _ ≤ (a' * Q + g * a * T + u * w084172) + (a' * Q + g * a * T + v * w084172) := add_le_add hnum hden
    _ ≤ _ := w382736
    _ ≤ _ := by
        have h2 : ((a : ℝ) + a' + 1) * (Q + 1) ≤
            (a + a' + 1) * ((max C₀ 0 + 1) * (w256841 t + 1)) :=
          mul_le_mul_of_nonneg_left w146387 (by positivity)
        calc _ ≤ _ * ((a + a' + 1) * ((max C₀ 0 + 1) * (w256841 t + 1))) :=
              mul_le_mul_of_nonneg_left h2 w336326
          _ = _ := by ring

private def w266133 (x : ℕ × ℕ) : ℕ :=
  (2 + 2 * x.1 * ((2 * x.1 + 1) *
    (((x.1 + 1) * (x.1 * (x.2 + x.1) + x.1) + x.1 * x.1) * x.1 + x.1)) +
    2 * ((x.1 + x.1 * x.1 + 1) * ((2 * x.1 + 1) * x.1))) * (x.1 + 1)

private lemma w706762 : Primrec w266133 := by
  unfold w266133
  repeat' first
    | exact Primrec.fst
    | exact Primrec.snd
    | exact Primrec.const _
    | refine Primrec.nat_add.comp ?_ ?_
    | refine Primrec.nat_mul.comp ?_ ?_

private lemma w834584 (d : ℕ) : Real.log ((d : ℝ) + 1) ≤ d := by
  have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + 1)
  linarith

private lemma w932461 {g e d k C₀ N c : ℕ} (hg : g ≤ N) (he : e ≤ N)
    (hd : d ≤ N) (hk : k ≤ N) (hC₀ : C₀ ≤ N) :
    (2 + 2 * (g : ℝ) * ((2 * d + 1) * (w273549 d (max (c : ℝ) 0) * d + d)) +
        2 * ((e + g * k + 1) * ((2 * d + 1) * d))) * (max (C₀ : ℝ) 0 + 1) ≤
      (w266133 (N, c) : ℝ) := by
  have w939040 : (g : ℝ) ≤ N := by exact_mod_cast hg
  have heR : (e : ℝ) ≤ N := by exact_mod_cast he
  have hdR : (d : ℝ) ≤ N := by exact_mod_cast hd
  have w942730 : (k : ℝ) ≤ N := by exact_mod_cast hk
  have w368059 : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  have w823810 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [d.cast_nonneg (α := ℝ)])
  have w463900 : Real.log ((d : ℝ) + 1) ≤ N := (w834584 d).trans hdR
  have hB : w273549 d (max (c : ℝ) 0) ≤
      ((N : ℝ) + 1) * (N * (c + N) + N) + N * N := by
    rw [max_eq_left (Nat.cast_nonneg c)]
    unfold w273549
    gcongr
  have hB0 : 0 ≤ w273549 d (max (c : ℝ) 0) := by
    rw [max_eq_left (Nat.cast_nonneg c)]
    unfold w273549
    positivity
  rw [max_eq_left (Nat.cast_nonneg C₀)]
  unfold w266133
  push_cast
  gcongr

theorem w335517 : w648320 := by
  rintro ⟨F, hFc, hF⟩
  refine ⟨fun N => w266133 (N, F N),
    w706762.to_comp.comp (Computable.id.pair hFc), ?_⟩
  intro 𝒞 N g e d K C₀ a₀ α hsize hg he hd hK hC₀ a a' L L' _ _ _ _ _ t y D w557457 n w253057 w926297 hV w361248
    w125360 w056706 hG w707638 w605702 hn hnS w555781 w858112
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := hsize
  have w742565 : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ θ : L,
      IntermediateField.adjoin ℚ {θ} = ⊤ → ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
        (F N : ℝ) * (logHeight ![(1 : L), θ] + 1) := by
    intro L _ _ w718289 θ hθ
    exact (hF N d hd L w718289 θ hθ).1
  obtain ⟨h0, hle⟩ := w368225 (e := e) w742565 a a' w926297 hV w361248 w125360 w056706 hG w707638 w605702 hn hnS
    w555781 w858112
  refine ⟨h0, hle.trans ?_⟩
  have w513829 : 0 ≤ w256841 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hκ := w932461 (c := F N) hg he hd hk hC₀
  have ha : (0 : ℝ) ≤ a + a' + 1 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ ha) (by linarith)

end w439130.w611278
