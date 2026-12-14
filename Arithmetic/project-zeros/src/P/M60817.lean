module
public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618
public import P.M31763
public import P.M59365
public import P.M03445


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w977403

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.Filter w920300.w047857

open Classical

private theorem w945195 {w : w178017} {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} {R R' o o' e : ℝ}
    (h : w790130 y R o) (hn : w623087 y' y e) (he : e ≤ 0) (hR : R ≤ R') (ho : o ≤ o') : w790130 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hu
    refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt hR ha)⟩
    rw [← h1]
    exact u.anti (by linarith)
  · have h3 := hn X hX
    linarith [dist_triangle u (y.Y X) (y'.Y X), dist_comm (y.Y X) (y'.Y X)]

private theorem w668909 {y T : ℝ} {k : ℕ} (hk : k ≠ 0) (hy : 0 ≤ y) (hT : y ^ k ≤ T) :
    y ≤ T ^ ((1 : ℝ) / k) := by
  calc y = (y ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hy hk).symm
    _ ≤ T ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hy k) hT (by positivity)
    _ = T ^ ((1 : ℝ) / k) := by rw [one_div]

theorem w754723 (hH : w416668) (hT : w920300.v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (w007812 : ℕ) (D R o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → w211475 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ w007812 →
    (w007812 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    w648824.w841544 sc →
    ∀ S : w908784 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.w514595 sc Q₁ ((w189047.w225257 (g a)).w321324 h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ v : v617641, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      w790130 (w889322.smul (w364621 v) (v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (w255945 r (w889322.v361912 fun a => (J a).tow223076.tow889322))))
        (((Fintype.card σ₀ * R' : ℕ) : ℝ) / ((Real.toNNReal (2 / 5 * h)) : ℝ)) (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200) := by
  refine ⟨0, fun ce _ => ⟨0, fun C _ A => ⟨2000 + 243 * (⌈|A|⌉₊ + 2), fun c hc => ?_⟩⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ w007812 D R o ε U δ hs hst hr1 hrm hmn w578199 w458178 w387727 w985840 w142431 hq'
    w569335 w424376 hε0 w316566 hD0 hD1 hR1 w713276 w116903 w122121 hδ w721042 w315701 w890153 S Q₀ Q₁ _ _ w307765 w146387 w790384 w146394 w977939 w463900 J R'
    w313588 w062886 v w573381
  haveI := w713276
  have hc1 : 2000 ≤ c := le_trans (Nat.le_add_right 2000 _) hc
  have w009678 : (⌈|A|⌉₊ + 2) * 243 ≤ c := by
    rw [mul_comm]
    exact le_trans (Nat.le_add_left _ _) hc
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) hc1)
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w285456 : (100 : ℝ) ≤ Θ := hst.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w141207 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ w650868 hk).trans hst.pow_le
  have w155282 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T := by
      rw [← pow_mul, show 2 * 1000 = 2000 by norm_num]
      exact w141207 2000 hc1
    have h2 := w668909 (k := 1000) (by norm_num) (pow_nonneg w423507 2) h1
    rwa [show ((1000 : ℕ) : ℝ) = 1000 by norm_num] at h2
  have w327485 : Θ + 4 ≤ Θ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right w285456 w423507
    rw [sq]
    linarith
  have hσ1 : 1 ≤ Fintype.card σ₀ := Fintype.card_pos
  have hMr : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have h2 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    exact le_mul_of_one_le_left h2 h1
  have w812362 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hst.names
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w351557 : ((w364621 v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> norm_num [w364621]
  have hρ : ((w364621 v : ℝ≥0) : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    push_cast
    linarith
  have hv' : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    rintro u rfl
    rcases w573381 with h | h | h
    · cases h
      norm_num
    · cases h
      norm_num
    · cases h
  have hY : (1 : ℝ) ≤ sc.Y := by
    have := (w883580.w020183.w177348 sc).2
    linarith
  have w597482 : (0 : ℝ) ≤ sc.Y := by linarith
  have w420040 : (1 : ℝ) ≤ h := by
    have h1 : sc.T ^ c ≤ h := hs.w712866
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ w857782
    linarith
  have w767044 : (0 : ℝ) < h := by linarith
  have w646872 : h ≤ (h * sc.T) ^ c := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right w767044.le w857782
    have h2 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
    exact h1.trans (le_self_pow₀ h2 hc0)
  have w085620 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ := by
    have hτ : sc.T * h⁻¹ ≤ sc.τ := hs.w849148
    have w957931 : (10 : ℝ) ≤ sc.T ^ 10 := by
      have := le_self_pow₀ w857782 (by norm_num : (10 : ℕ) ≠ 0)
      linarith
    have w515559 : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ hY (Nat.le_mul_of_pos_left _ (by norm_num))
    have w625366 : (0 : ℝ) ≤ sc.Y ^ (3 * sc.n) := pow_nonneg w597482 _
    have w841375 : sc.Y ^ (3 * sc.n) * h ≤ q' := le_trans (mul_le_mul_of_nonneg_left w646872 w625366) hq'
    have w261472 : sc.Y ^ (3 * sc.n) * h * sc.T ^ 10 ≤ Q₀ :=
      le_trans (mul_le_mul_of_nonneg_right w841375 (pow_nonneg w404670.le 10)) w307765
    have h1 : 10 * sc.Y ^ sc.n ≤ sc.T ^ 10 * sc.Y ^ (3 * sc.n) :=
      mul_le_mul w957931 w515559 (pow_nonneg w597482 _) (pow_nonneg w404670.le 10)
    have w551961 : 0 ≤ sc.T * h⁻¹ := mul_nonneg w404670.le (inv_nonneg.mpr w767044.le)
    calc 10 * sc.Y ^ sc.n * sc.T ≤ (sc.T ^ 10 * sc.Y ^ (3 * sc.n)) * sc.T := mul_le_mul_of_nonneg_right h1 w404670.le
      _ = sc.T * (sc.Y ^ (3 * sc.n) * sc.T ^ 10) := by ring
      _ = (sc.T * h⁻¹) * (sc.Y ^ (3 * sc.n) * h * sc.T ^ 10) := by
        field_simp
      _ ≤ sc.τ * Q₀ := mul_le_mul hτ w261472 (by positivity) (by linarith [sc.w282656])
  have hE := v173046.w341179 (Q := fun _ : σ₀ × Fin (r + 1) => Q₁)
    (Q' := fun _ : σ₀ × Fin (r + 1) => Q₀) w890153 v hv' 0 (w364621 v) hρ (fun α => J α.1) (fun _ => w085620)
    (fun _ => w463900) hnm
  have hN := (v173046.w074270 (q' := fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
    (w470689.w462082 w r J)).smul (w364621 v)
  refine w945195 hE hN (by simp) ?_ ?_
  ·
    have w889915 : 0 < 2 / 5 * h := by linarith
    rw [Real.coe_toNNReal _ w889915.le, le_div_iff₀ w889915]
    push_cast
    have hσ : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have w513716 : (0 : ℝ) ≤ R' := Nat.cast_nonneg _
    have h1 := le_mul_of_one_le_left w513716 hσ
    have h2 : sc.G ^ 2 * (2 / 5 * h) = 2 / 5 * h * sc.G ^ 2 := mul_comm _ _
    linarith
  ·
    have w305391 : (Θ ^ (⌈|A|⌉₊ + 2)) ^ 243 ≤ sc.T := by
      rw [← pow_mul]
      exact w141207 _ w009678
    have w116539 := w668909 (k := 243) (by norm_num) (pow_nonneg w423507 _) w305391
    have w032394 : w648824.v670591 sc 5 = (sc.T ^ ((1 : ℝ) / ((243 : ℕ) : ℝ)))⁻¹ := by
      unfold w648824.v670591
      rw [Real.rpow_neg w404670.le]
      norm_num
    have w508348 : 0 < Θ ^ A := Real.rpow_pos_of_pos (by linarith) A
    have hA : Θ ^ A * 200 ≤ Θ ^ (⌈|A|⌉₊ + 2) := by
      have h1 : Θ ^ A ≤ Θ ^ (⌈|A|⌉₊ : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le w650868 ((le_abs_self A).trans (Nat.le_ceil _))
      have h2 : (200 : ℝ) ≤ Θ ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right w285456 w423507
        rw [sq]
        linarith
      rw [pow_add]
      exact mul_le_mul h1 h2 (by norm_num) (pow_nonneg w423507 _)
    have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    have w532320 : 0 < Θ ^ (⌈|A|⌉₊ + 2) := pow_pos (by linarith) _
    rw [w032394, Real.rpow_neg w423507]
    have hfin : (Θ ^ A * 200)⁻¹ ≤ (Θ ^ A)⁻¹ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200 := by
      rw [mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (inv_nonneg.mpr w508348.le) hM1) (by norm_num)
    exact ((inv_anti₀ w532320 w116539).trans (inv_anti₀ (mul_pos w508348 (by norm_num)) hA)).trans hfin

end w920300.v599355.w977403
