import P.M12331

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w616241
open w018216 w018216.v568754 w018216.M Polynomial NumberField Module Height Filter Topology
open scoped Classical

def w630835 (de : ℕ) : ℕ := (4 * de + 1) * (4 * de + 2)

theorem w858580 (de : ℕ) : (1 : ℝ) ≤ w630835 de := by
  exact_mod_cast Nat.mul_pos (by omega : 0 < 4 * de + 1) (by omega : 0 < 4 * de + 2)

theorem w405602 {de : ℕ} (hde : 1 ≤ de) (K : Type) [Field K] [NumberField K] (f : w247009 K de) (v : Fin 2 → K)
    (w573381 : v ≠ 0) : |logHeight (f.v089970 v) - de * logHeight v| ≤ w630835 de * v115716 f := by
  have h4 := C.w063494
  have h0 := w776136
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  rw [show (w630835 (n + 1) : ℝ) = (4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5 by rw [w630835]; push_cast; ring]
  have hL := v388482 h4 h0 n f v w573381
  have hU := v645221 h0 n f v w573381
  have w632629 : 0 ≤ w458449 (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have w579870 : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have w240261 : v568754.v115716 f = finrank ℚ K + w458449 (n + 1) ![f.F, f.G] := rfl
  have w239942 : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have w667311 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have w143865 : (0 : ℝ) ≤ n := by positivity
  rw [w240261, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg w579870 w143865, mul_nonneg w632629 w143865, mul_nonneg w579870 (mul_nonneg w143865 w143865),
      mul_nonneg w632629 (mul_nonneg w143865 w143865), mul_le_mul_of_nonneg_left w239942 w579870]
  · nlinarith [mul_nonneg w579870 w143865, mul_nonneg w632629 w143865, mul_nonneg w579870 (mul_nonneg w143865 w143865),
      mul_nonneg w632629 (mul_nonneg w143865 w143865), mul_le_mul_of_nonneg_left w667311 w579870]

def v602443 (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.v089970^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (w573381 f v)) ∧
    0 ≤ w573381 f v ∧ |w573381 f v - logHeight v| ≤ C * v115716 f ∧ w573381 f (f.v089970 v) = de * w573381 f v ∧
    (∀ c : K, c ≠ 0 → w573381 f (c • v) = w573381 f v) ∧ w573381 f (w752720 (w231031 v)) = w573381 f v

theorem w727006 {de : ℕ} (hde : 2 ≤ de) : v602443 de (w630835 de) := by
  have m0 := w776136
  have w066881 := w405602 (de := de) (by omega)
  rw [← max_eq_left (w858580 de)]
  generalize (w630835 de : ℝ) = C at w066881
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have w109557 : (0 : ℝ) < de := by linarith
  intro K _ _ f
  obtain ⟨-, -, -, -, -, -, -, ne, w942729⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.v089970^[n] v ≠ 0 := fun v w573381 n => by
    induction n with
    | zero => exact w573381
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ v115716 f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have w858269 : 0 ≤ max C 1 * v115716 f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.v089970^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.v089970^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * v115716 f / 2 / 2 ^ n := fun v w573381 n => by
    have h := (w066881 K f _ (it v w573381 n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.v089970 (f.v089970^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.v089970^[n] v) / (de : ℝ) ^ n = (logHeight (f.v089970 (f.v089970^[n] v)) - de * logHeight (f.v089970^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos w109557 _), div_div, ← pow_succ']
    exact div_le_div₀ w858269 h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.v089970^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (w573381 f v)) :=
    fun v w573381 => (cauchySeq_of_le_geometric_two (step v w573381)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → w573381 f (c • v) = w573381 f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.v089970^[n] (c • v) = c' • f.v089970^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, w942729]⟩
    unfold w573381
    congr 1
    funext n
    obtain ⟨c', h', e⟩ := this n
    rw [e, logHeight_smul_eq_logHeight _ h']
  intro v h0
  refine ⟨lim v h0, ge_of_tendsto' (lim v h0) fun n => div_nonneg (logHeight_nonneg _) (by positivity), ?_, ?_,
    scale v, ?_⟩
  · have := dist_le_of_le_geometric_two_of_tendsto₀ (step v h0) (lim v h0)
    rwa [dist_comm, Real.dist_eq, Function.iterate_zero_apply, pow_zero, div_one] at this
  · refine tendsto_nhds_unique (lim _ (ne v h0)) ?_
    refine ((((tendsto_add_atTop_iff_nat 1).2 (lim v h0))).const_mul (de : ℝ)).congr fun n => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  · obtain ⟨c, hc, e⟩ := w300491.w317189 h0
    rw [e, scale v c hc]

theorem w746093 {de : ℕ} (hde : 2 ≤ de) : w332475 de (4 * w630835 de) := by
  have t := w913308
  have m0 := t.m0
  have w743280 := t.w743280
  have w399601 := t.w399601 m0
  have w617312 := t.w617312
  have w708603 := t.w708603 m0 t.m1 (t.w894543 m0 (t.w066881 w137436.w905775 m0))
  have h3 := w727006 hde
  have w234689 := w858580 de
  generalize (w630835 de : ℝ) = w534748 at h3 w234689
  have fac : ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (v : Fin 2 → K), v ≠ 0 →
      0 ≤ v568754.w573381 f v ∧ |v568754.w573381 f v - logHeight v| ≤ w534748 * v568754.v115716 f ∧ v568754.w573381 f (f.v089970 v) = de * v568754.w573381 f v :=
    fun K _ _ f v w573381 => ⟨(h3 K f v w573381).2.1, (h3 K f v w573381).2.2.1, (h3 K f v w573381).2.2.2.1⟩
  have w713276 : ∀ (K : Type) [Field K] (f : w247009 K de) (v : Fin 2 → K), v ≠ 0 → f.v089970 v ≠ 0 :=
    fun K _ f => (m0 K de f).2.2.2.2.2.2.2.1
  have w438084 : ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de), 0 ≤ v568754.v115716 f := by
    intro K _ _ f
    unfold v568754.v115716 w458449
    have := logHeight_nonneg (w029893 de ![f.F, f.G])
    positivity
  intro K _ _ f U hU
  have w041014 : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine ⟨fun i hi => w164426 w743280 w399601 hde f w534748 _ (w713276 K f) (fac K f) (by linarith) i hi, ?_⟩
  intro P i₀ i₁ J X hs₀ hs₁ hE hX L _ _ s
  obtain ⟨g, hlift⟩ := w617312 K L s de f
  obtain ⟨w240261, -, hvs⟩ := w708603 de hde K L s f g hlift
  obtain ⟨g', hg'⟩ := w743280 L de J g
  obtain ⟨w513159, w308868, hcop, htop, -, -, w700420, -, -⟩ := m0 L (de ^ J) g'
  have w718289 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hUg : 4 * w534748 * v568754.v115716 g ≤ U * finrank ℚ L := by
    have h : (finrank ℚ K : ℝ) * (4 * w534748 * v568754.v115716 g) ≤ finrank ℚ K * (U * finrank ℚ L) := by
      calc (finrank ℚ K : ℝ) * (4 * w534748 * v568754.v115716 g) = 4 * w534748 * (finrank ℚ K * v568754.v115716 g) := by ring
        _ = 4 * w534748 * (finrank ℚ L * v568754.v115716 f) := by rw [w240261]
        _ = finrank ℚ L * (4 * w534748 * v568754.v115716 f) := by ring
        _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hU w718289.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h w041014
  have w400209 : 1 ≤ de ^ J := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hB₁, hB₀⟩ := w999768 (v568754.w255389 g'.F) (v568754.w255389 g'.G) (de ^ J) w400209 hcop htop
  have w996026 := fac L g
  have w453135 := w660693 g (w713276 L g) (fun v w573381 => (w996026 v w573381).2.2)
  have hi₀ : 1 ≤ i₀ := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · exfalso
      have h1 := P.hm
      have h2 := P.w078760
      rw [hs₀, h, pow_zero, one_pow] at h1
      omega
    · exact h
  have hi₁ : 1 ≤ i₁ := by
    rcases Nat.eq_zero_or_pos i₁ with h | h
    · exfalso
      have h1 := P.hs₁
      have h2 := P.w078760
      rw [hs₁, h, pow_zero] at h1
      omega
    · exact h
  have w382437 := w438084 L g
  refine ⟨⟨fun x => v568754.w573381 g ![x, 1], fun x => (w996026 _ (w937067 x)).1, fun x => ?_,
    v568754.w255389 g'.F, v568754.w255389 g'.G, by rw [hE]; exact w513159, by rw [hE]; exact w308868, hB₁, hB₀,
    fun x hx => ?_, ?_, ?_⟩, ?_⟩
  ·
    show |v568754.w573381 g ![x, 1] - logHeight₁ x| ≤ U * finrank ℚ L
    rw [logHeight₁_eq_logHeight]
    have h := (w996026 _ (w937067 x)).2.1
    nlinarith
  ·
    have hw : (![(v568754.w255389 g'.F).eval x, (v568754.w255389 g'.G).eval x] : Fin 2 → L) ≠ 0 := fun h =>
      hx (by simpa using congrFun h 1)
    have e1 : (![(v568754.w255389 g'.F).eval x / (v568754.w255389 g'.G).eval x, 1] : Fin 2 → L) =
        ((v568754.w255389 g'.G).eval x)⁻¹ • ![(v568754.w255389 g'.F).eval x, (v568754.w255389 g'.G).eval x] := by
      funext i
      fin_cases i
      · simp [div_eq_inv_mul]
      · simp [hx]
    show v568754.w573381 g ![(v568754.w255389 g'.F).eval x / (v568754.w255389 g'.G).eval x, 1] = (P.E : ℝ) * v568754.w573381 g ![x, 1]
    rw [e1, (h3 L g _ hw).2.2.2.2.1 _ (inv_ne_zero hx), ← w700420, hg', (w453135 J _ (w937067 x)).2, hE]
    push_cast
    ring
  ·
    show w775258 (U * finrank ℚ L) P.s₀ {x | (P.s₀ : ℝ) * v568754.w573381 g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₀]
    exact w164426 w743280 w399601 hde g w534748 _ (w713276 L g) w996026 hUg i₀ hi₀
  ·
    show w775258 (U * finrank ℚ L) P.s₁ {x | (P.s₁ : ℝ) * v568754.w573381 g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₁]
    exact w164426 w743280 w399601 hde g w534748 _ (w713276 L g) w996026 hUg i₁ hi₁
  ·
    intro x hx
    obtain ⟨hx1, hxh⟩ := hX x hx
    obtain ⟨w920957, w571671⟩ := hvs ![x, 1] (w937067 x)
    have w410163 : (fun i => s ((![x, 1] : Fin 2 → K) i)) = ![s x, 1] := by
      funext i
      fin_cases i <;> simp
    rw [w410163] at w920957 w571671
    obtain ⟨c, hc, w144612⟩ := w571671 J
    have hB : (![(v568754.w255389 g'.F).eval (s x), (v568754.w255389 g'.G).eval (s x)] : Fin 2 → L) =
        c • fun i => s (f.v089970^[J] ![x, 1] i) := by
      rw [← w700420, hg', w144612]
    have hb1 := congrFun hB 1
    have w055743 := congrFun hB 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at w055743 hb1
    refine ⟨?_, ?_, ?_⟩
    · show (v568754.w255389 g'.G).eval (s x) ≠ 0
      rw [hb1]
      exact mul_ne_zero hc ((_root_.map_ne_zero s).mpr hx1)
    · show s (f.v089970^[J] ![x, 1] 0 / f.v089970^[J] ![x, 1] 1) =
        (v568754.w255389 g'.F).eval (s x) / (v568754.w255389 g'.G).eval (s x)
      rw [w055743, hb1, map_div₀, mul_div_mul_left _ _ hc]
    · show (P.E : ℝ) * P.s₀ * v568754.w573381 g ![s x, 1] ≤ U * finrank ℚ L
      have h : (finrank ℚ K : ℝ) * ((P.E : ℝ) * P.s₀ * v568754.w573381 g ![s x, 1]) ≤
          finrank ℚ K * (U * finrank ℚ L) := by
        calc _ = (P.E : ℝ) * P.s₀ * (finrank ℚ K * v568754.w573381 g ![s x, 1]) := by ring
          _ = (P.E : ℝ) * P.s₀ * (finrank ℚ L * v568754.w573381 f ![x, 1]) := by rw [w920957]
          _ = finrank ℚ L * ((P.E : ℝ) * P.s₀ * v568754.w573381 f ![x, 1]) := by ring
          _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hxh         w718289.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h w041014

end w616241
