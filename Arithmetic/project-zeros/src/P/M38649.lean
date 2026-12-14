module

public import P.M34784
public import P.M67811
public import P.M00699
public import P.M67785
public import P.M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w191304

theorem w292409 (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  exact Real.log_pow 2 k

theorem w971488 {T : ℝ} (hT : 0 < T) {a b n k : ℕ} (hab : a + 2 * n ≤ b)
    (hk : (k : ℝ) * Real.log T ≤ n) : ((2 ^ a : ℕ) : ℝ) * T ^ k ≤ ((2 ^ b : ℕ) : ℝ) := by
  have w667311 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
    rw [← Real.log_le_log_iff (pow_pos hT k) (by positivity : (0 : ℝ) < 2 ^ (2 * n)), Real.log_pow,
      Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left w667311 hn]
  push_cast
  calc (2 : ℝ) ^ a * T ^ k ≤ 2 ^ a * 2 ^ (2 * n) := by gcongr
    _ = 2 ^ (a + 2 * n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem w986904 {T Θ t τ : ℝ} (hΘ : 1 ≤ Θ) (w671688 : Θ ^ 4 ≤ T) (w846707 : 0 ≤ t) (htT : t ≤ T)
    (w551961 : 0 ≤ τ) (hτ : τ ≤ Θ ^ 4 * (T ^ 4)⁻¹) : w883580.w001460 τ t ≤ 2 * T⁻¹ := by
  have hT : 1 ≤ T := le_trans (one_le_pow₀ hΘ) w671688
  have w404670 : 0 < T := by linarith
  have w172530 : T ≠ 0 := w404670.ne'
  have w423507 : 0 < Θ := by linarith
  have ha : 0 < T / Θ := div_pos w404670 w423507
  have h1 : τ ≤ ((T / Θ) ^ 4)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv]
    exact hτ
  have w341115 : τ ^ ((3 : ℝ) / 4) ≤ ((T / Θ) ^ 3)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (((T / Θ) ^ 4)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow w551961 h1 (by norm_num)
      _ = ((T / Θ) ^ 3)⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (T / Θ) 4, ← Real.rpow_mul ha.le,
          show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : ((T / Θ) ^ 3)⁻¹ ≤ (T ^ 2)⁻¹ := by
    rw [div_pow, inv_div, div_le_iff₀ (by positivity)]
    have e1 : (T ^ 2)⁻¹ * T ^ 3 = T := by
      field_simp
    rw [e1]
    nlinarith [pow_le_pow_right₀ hΘ (show 3 ≤ 4 by norm_num)]
  have h3 : τ * t ≤ (T ^ 2)⁻¹ := by
    calc τ * t ≤ Θ ^ 4 * (T ^ 4)⁻¹ * T := mul_le_mul hτ htT w846707 (by positivity)
      _ ≤ T * (T ^ 4)⁻¹ * T := by gcongr
      _ = (T ^ 2)⁻¹ := by
        field_simp
  have h4 : 3 * τ ^ ((3 : ℝ) / 4) + τ * t ≤ (2 * T⁻¹) ^ 2 := by
    have e2 : (2 * T⁻¹) ^ 2 = 4 * (T ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow]
      norm_num
    rw [e2]
    linarith
  unfold w883580.w001460
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * t) ≤ Real.sqrt ((2 * T⁻¹) ^ 2) := Real.sqrt_le_sqrt h4
    _ = 2 * T⁻¹ := Real.sqrt_sq (by positivity)

theorem w495008 {sc : w883580.w816080} {k : ℕ} (hk : k ≤ 9) : w648824.v670591 sc k ≤ w648824.v670591 sc 9 := by
  unfold w648824.v670591
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.w487912])
  rw [neg_le_neg_iff]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk

end w920300.v468098.w167928.w191304

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244
set_option maxHeartbeats 800000 in
theorem w134137 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ,
    ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ : ℤ} {σ : Type} [Fintype σ]
      [DecidableEq σ] [Nonempty σ] {K P' P : σ → w189047} {e ex e₂ e₃ : ℕ} {D R o ε U δ δ₁ : ℝ}
      (θ : ℝ≥0) (u : w889322 w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (2 * Fintype.card σ) → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ w743383 →
    m ≤ sc.n → (∀ α, (K α).v364617 m k₀ (w517947 η)) → (∀ α, (P' α).v364617 m k₀ (w517947 η)) →
    (∀ α, (P α).v364617 m k₀ (w517947 η)) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → (e : ℝ) * Real.log 2 ≤ w743383 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 →
    3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → ex + 2 * sc.n ≤ e → e₂ + 2 * sc.n ≤ e →
    e₃ + 4 * sc.n ≤ ex → e₃ + 4 * sc.n ≤ e₂ → m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₃ * Real.log 2 →
    (∀ J : ∀ α, w.w514595 sc (2 ^ e) (w858600 h η K α),
      w623087 u (w889322.v361912 fun α => (J α).tow223076.tow889322) (ε * Real.sqrt (Fintype.card σ))) →
    v542217 u R D o → w648824.w974681 sc (w858600 h η K) u (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, w551197 w sc (2 ^ e₂) (w858600 h η P' α), (∀ α, w648824.w464626 (ζ α)) →
      Le w961946 u (w889322.v361912 fun α => (ζ α).tow889322) (δ₁ * Real.sqrt (Fintype.card σ))) →
    v974137 u (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹ →
    Nonempty (w045493 w sc h η σ θ K P e ex e₃ (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)
      (sc.T ^ (1 / 1000 : ℝ)) 22 (sc.T)⁻¹ (3 * sc.n * Real.log sc.Y) (U - Θ) (2 * δ + η) (2 * δ₁ + η)) := by
  obtain ⟨cs, hsa⟩ := w768876
  obtain ⟨w308147, hF⟩ := w707852 (cs + 1000)
  obtain ⟨w748458, w420320, hsup⟩ := w520694 hH
  refine ⟨max w308147 w748458, max w420320 (cs + 1000), fun ce hce => ?_⟩
  obtain ⟨cf, hcf⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨w144888, hcu⟩ := hsup ce (le_of_max_le_right hce)
  refine ⟨cf + w144888 + (cs + 1000), ?_⟩
  intro B x w743383 Θ w sc h η m k₀ σ _ _ _ K P' P e ex e₂ e₃ D R o ε U δ δ₁ θ u hx hst hk₀ hX hm hK hP' hP
    w663229 w258792 hKP w503590 w721042 w315701 w221876 hR hD0 hD w116903 ho he w522544 hδ w189869 hδ₁ hε0 hε hlo hex he₂ w673257 w660609 w100591
    w752278 w775088 w726839 w974735 w245098
  obtain ⟨w889606, w681963, -, -, -, -, w181890, w953941, w041950, w112154⟩ :=
    hcf hx (w456370.mono hx (by omega) (le_max_right _ _) le_rfl hst)
  have w725189 := w456370.mono (c' := w144888) (C₀' := w420320) hx (by omega) (le_max_left _ _) le_rfl hst
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w285456 : (100 : ℝ) ≤ Θ := hst.step.ge
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans w112154
  have w767044 : (0 : ℝ) < h := by linarith
  have w262360 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have hlh : ((cs + 1000 : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) w112154
  push_cast at hlh
  have w311977 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul w767044.ne' w404670.ne'
  have w045678 : 0 ≤ Real.log h := Real.log_nonneg w420040
  have w911763 : Real.log (h * sc.T) ≤ Θ := hst.step.hT
  have w629137 : (0 : ℝ) ≤ cs := Nat.cast_nonneg cs
  have w589999 : Real.log h + Real.log sc.T ≤ Θ := w311977 ▸ w911763
  have w638520 : 1000 * Real.log sc.T ≤ Θ := by linarith [mul_nonneg w629137 w262360]
  have w607361 : ((cs : ℝ) + 1000) * Real.log sc.T ≤ sc.n := by
    have hc := hst.w731378
    have h1 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [w311977]; linarith
    have h2 : 0 ≤ Real.log (h * sc.T) := by linarith
    push_cast at hc
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs + 1000),
      mul_nonneg (by positivity : (0 : ℝ) ≤ cf + w144888) h2]
  have w525085 : ((10 : ℕ) : ℝ) * Real.log sc.T ≤ sc.n := by push_cast; linarith [mul_nonneg w629137 w262360]
  have w323540 : (cs : ℝ) * Real.log sc.T ≤ sc.n := by linarith
  have w472762 : Θ ^ (cs + 1000) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    w041950.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have htT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w846707 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w404670.le _
  have w389814 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := (pow_le_pow_right₀ w650868 (by omega)).trans w472762
  have w920158 : Θ ^ 4 ≤ sc.T := ((pow_le_pow_right₀ w650868 (by omega)).trans w472762).trans htT
  have w723327 : Θ ^ 3 ≤ sc.T := w389814.trans htT
  have w155282 : 100 * Θ ≤ Θ ^ 2 := by linarith [mul_le_mul_of_nonneg_right w285456 w423507.le]
  have w134156 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by linarith [mul_le_mul_of_nonneg_right w285456 (sq_nonneg Θ)]
  have w671688 : Θ ≤ sc.T := by linarith
  have w458178 : 0 < η := hst.step.w910063
  have w289208 : Θ⁻¹ ≤ η := (inv_le_comm₀ w458178 w423507).mp hst.step.eta
  have w076856 : 0 ≤ w648824.v670591 sc 9 := Real.rpow_nonneg w404670.le _
  have hE : 100 * w648824.v670591 sc 9 ≤ η := by
    have : 100 ≤ Θ ^ (cs + 1000) := w285456.trans (le_self_pow₀ w650868 (by omega))
    linarith [mul_le_mul_of_nonneg_right this w076856]
  have w179835 : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
  have hTi : 10000 * (sc.T)⁻¹ ≤ η := by
    have : 10000 * (sc.T)⁻¹ ≤ Θ⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ w404670, inv_mul_eq_div, le_div_iff₀ w423507]
      linarith
    linarith
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have w105442 : 2 * (Fintype.card σ : ℝ) ≤ Θ := by exact_mod_cast hst.step.names
  have w675488 : (e : ℝ) * Real.log 2 ≤ Θ := he.trans hst.w183412
  have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w437485 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have w298783 : (0 : ℝ) ≤ (e : ℝ) * Real.log 2 := by positivity
  have w981415 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.step.w370372
  have w345045 : (θ : ℝ) ≤ 1 := by exact_mod_cast w258792
  have he'' : sc.e ≤ (sc.T ^ cs)⁻¹ :=
    w681963.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
  have w885901 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  obtain ⟨w028520, -⟩ := hcu hx w725189 hk₀ hX hm w885901
  have w554925 : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (e : ℝ) * Real.log 2 + 1 ≤ 2 * Θ := by linarith
    linarith [mul_le_mul w105442 h1 (by positivity) w423507.le]
  have w734712 : 3 * sc.n * Real.log sc.Y + 30 * Real.log sc.T ≤ U := by linarith
  have w113073 : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := fun _ => by
    rw [w191304.w292409]; linarith
  have w860100 : (1 : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := by linarith
  have w011590 : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    rw [w191304.w292409]; linarith
  have w910293 : ∀ _α : σ, (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₃ : ℕ) : ℝ) :=
    fun _ => by rw [w191304.w292409]; exact w100591
  have w460414 : ∀ _α : σ, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    w191304.w971488 w404670 hex w525085
  have w098901 : ∀ _α : σ, ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    w191304.w971488 w404670 he₂ w525085
  have w848999 : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ex : ℕ) : ℝ) := fun _ =>
    w191304.w971488 w404670 (by omega) w525085
  have w855275 : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e₂ : ℕ) : ℝ) := fun _ =>
    w191304.w971488 w404670 (by omega) w525085
  have w314598 : ∀ _α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ cs ≤ ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) := fun _ =>
    w191304.w971488 w404670 le_rfl w323540
  have hc0 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr w404670
  have w881285 : ∀ _α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := fun _ => by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have w429820 : ∀ _α : σ, Real.log ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    have hc1 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
      have := Nat.ceil_lt_add_one w404670.le
      linarith
    have hlc : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) w404670.ne']
      exact Real.log_le_log hc0 hc1
    push_cast
    rw [Real.log_mul (by positivity) (pow_pos hc0 10).ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have w344787 : ∀ _α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ e : ℕ) : ℝ) := fun _ => by
    rw [w191304.w292409]; exact hlo
  have w822857 : (ex : ℝ) ≤ e := by exact_mod_cast (show ex ≤ e by omega)
  have w717740 : (ex : ℝ) * Real.log 2 ≤ (e : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right w822857 w667311.le
  have w595136 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hNe : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ := mul_le_mul w105442 w675488 w298783 w423507.le
  have w392777 : ∑ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [w191304.w292409, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg w595136 w298783]
  have f32 : ∑ _α : σ, Real.log ((2 ^ ex : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [w191304.w292409, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg w595136 w298783, mul_le_mul_of_nonneg_left w717740 w595136]
  have w583452 : Real.log ((∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) * ∏ _α : σ, ((2 ^ ex : ℕ) : ℝ)) ≤ Θ ^ 2 := by
    simp only [Finset.prod_const, Finset.card_univ]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, w191304.w292409,
      w191304.w292409]
    linarith [mul_le_mul_of_nonneg_left w717740 w595136]
  have hrange : R + 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) + 20 ≤ Θ ^ 3 := by
    have hlg : Real.log (Θ / (sc.T)⁻¹) = Real.log Θ + Real.log sc.T := by
      rw [div_inv_eq_mul, Real.log_mul w423507.ne' w404670.ne']
    have w691835 : Real.log Θ ≤ Real.log sc.T := Real.log_le_log w423507 w671688
    have w506095 : 0 ≤ Real.log Θ := Real.log_nonneg w650868
    have w965683 : (0 : ℝ) ≤ θ := θ.2
    have hA : ((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 3 * (1 + Θ / 500) := by
      rw [hlg]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have hB : 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 200 * Θ * (3 * (1 + Θ / 500)) := by
      calc 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹))
          = 200 * Θ * (((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹))) := by ring
        _ ≤ 200 * Θ * (3 * (1 + Θ / 500)) := mul_le_mul_of_nonneg_left hA (by positivity)
    linarith
  have w483923 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have w240912 : (10 : ℝ) ^ 6 ≤ sc.T := by linarith
    have w017821 : 10 ^ 4 * Θ ≤ sc.T := by linarith
    have w944431 : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by linarith [mul_le_mul w240912 w017821 (by positivity) w404670.le]
    linarith [mul_le_mul_of_nonneg_left w944431 w767044.le]
  have hp2 : ∀ k : ℕ, NeZero (2 ^ k) := fun k => ⟨by positivity⟩
  have w307765 : NeZero (2 ^ e * ⌈sc.T⌉₊ ^ 10) :=
    ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by positivity) (pow_pos (Nat.ceil_pos.mpr w404670) _))⟩
  obtain ⟨st, hy, w847363, w305320⟩ := hsa (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
    (z := (e : ℝ) * Real.log 2 + 1) (σ := σ) (K := K) (P' := P') (P := P)
    (q := fun _ => 2 ^ e) (qx := fun _ => 2 ^ ex) (q₁ := fun _ => 2 ^ e₂) (q₁' := fun _ => 2 ^ (e₃ + 2 * sc.n))
    (q₃ := fun _ => 2 ^ e₃) (Q := fun _ => 2 ^ e * ⌈sc.T⌉₊ ^ 10) (R := R) (D := D) (o := o) (ε := ε) (δ := δ)
    (δ₁ := δ₁) (S := sc.T ^ (1 / 1000 : ℝ)) (Λ := 2) (e₀ := (sc.T)⁻¹) (w413510 := h * sc.T ^ 2) (S₁ := sc.T)
    (w480636 := (sc.T)⁻¹) (s := Θ) θ u w889606 he'' w028520 hK hP' hP w663229 w258792 hKP w503590 w554925 w885901 w734712 w113073 w860100 w011590 w910293
    w460414 w098901 w848999 w855275 w314598 w881285 w429820 w752278 w344787 w775088 w726839 w974735 w245098 w392777 f32 w181890 w650868 w671688 w583452 (hR.trans w671688)
    (hrange.trans w723327) w483923
  have w706330 : D + 20 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
      rw [Real.log_mul w767044.ne' (by positivity), Real.log_pow]
      push_cast
      linarith
    have w308160 : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le w420040 (one_le_pow₀ w857782))
    have w376869 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ w857782 (by omega)).trans w112154
    have h7 : 40 * sc.T ^ 7 ≤ sc.T ^ 8 := by
      have := mul_le_mul_of_nonneg_right (show (40 : ℝ) ≤ sc.T by linarith) (pow_pos w404670 7).le
      linarith [this]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 20 * sc.T ^ 6),
      mul_le_mul_of_nonneg_left w671688 (by positivity : (0 : ℝ) ≤ 40 * sc.T ^ 6)]
  have w882716 : o + (20 + 4 * (θ : ℝ)) * (sc.T)⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have h1 : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * (sc.T)⁻¹ := by
      rw [show (-(9 / 10 : ℝ)) = 1 / 10 + (-1) by norm_num, Real.rpow_add w404670, Real.rpow_neg_one]
    have h2 : Θ ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 1000 : ℝ) ≤ 1 / 10 by norm_num)
      linarith
    rw [h1]
    linarith [mul_le_mul_of_nonneg_right h2 w179835,
      mul_le_mul_of_nonneg_right (show 20 + 4 * (θ : ℝ) ≤ Θ by linarith) w179835]
  have w677144 : ε + w648824.w729643 sc ≤ ε + η := by
    have := w191304.w495008 (sc := sc) (k := 3) (by norm_num)
    unfold w648824.w729643
    linarith
  obtain ⟨st', hy'⟩ := v568754.mono w706330 hrange w882716 w677144 st
  have hr0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hr1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  refine ⟨⟨st', ?_, ?_, ?_⟩⟩
  · rw [hy', hy]
    exact v477383.w892367 _ (v477383.w132258 (w648824.w471327 w258792 w245098 w392777 f32) (by norm_num) le_rfl)
  · intro w935852 _ w305288 w757490 J
    rw [hy']
    refine v477383.w879698 (w847363 w935852 w305288 (fun i => ⟨(w757490 i).1, (w757490 i).2.trans (by linarith)⟩) J) ?_
    rw [Fintype.card_sum]
    push_cast
    have hs : Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ) ≤ 3 / 2 * Real.sqrt (Fintype.card σ) := by
      rw [show (3 / 2 : ℝ) * Real.sqrt (Fintype.card σ) = Real.sqrt ((3 / 2) ^ 2 * Fintype.card σ) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h4 := w191304.w495008 (sc := sc) (k := 4) (by norm_num)
    have w560937 : 0 ≤ w648824.v670591 sc 4 := Real.rpow_nonneg w404670.le _
    calc (δ + w648824.v670591 sc 4) * Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ)
        ≤ (δ + w648824.v670591 sc 4) * (3 / 2 * Real.sqrt (Fintype.card σ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (2 * δ + η) * Real.sqrt (Fintype.card σ) := by
          linarith [mul_le_mul_of_nonneg_right
            (show 3 / 2 * δ + 3 / 2 * w648824.v670591 sc 4 ≤ 2 * δ + η by linarith) hr0]
  · intro w748354 hζ
    rw [hy']
    refine v477383.w879698 (w305320 w748354 hζ) ?_
    have w475587 : (Fintype.card σ : ℝ) ≤ Θ ^ 4 := by
      linarith [mul_le_mul_of_nonneg_right w650868 (by positivity : (0 : ℝ) ≤ Θ ^ 3)]
    have w216720 : (0 : ℝ) < sc.T ^ 4 := by positivity
    have w578897 : w001460 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ := by
      refine w191304.w986904 w650868 w920158 w846707 htT (by positivity) ?_
      calc (sc.T ^ 9)⁻¹ ≤ (sc.T ^ 4)⁻¹ := inv_anti₀ w216720 (pow_le_pow_right₀ w857782 (by norm_num))
        _ ≤ Θ ^ 4 * (sc.T ^ 4)⁻¹ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ w650868)
    have w053627 : w001460 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ :=
      w191304.w986904 w650868 w920158 w846707 htT (by positivity)
        (mul_le_mul_of_nonneg_right w475587 (by positivity))
    have h3 := w191304.w495008 (sc := sc) (k := 3) (by norm_num)
    have h2 := w191304.w495008 (sc := sc) (k := 2) (by norm_num)
    have w687945 : 0 ≤ w648824.v670591 sc 3 := Real.rpow_nonneg w404670.le _
    linarith [mul_le_mul_of_nonneg_right h3 hr0, mul_le_mul_of_nonneg_right h2 hr0,
      mul_le_mul_of_nonneg_left hr1 w076856, mul_le_mul_of_nonneg_left hr1 w179835,
      mul_le_mul_of_nonneg_right (show 55 * (sc.T)⁻¹ + 8 * w648824.v670591 sc 9 ≤ η by linarith) hr0]

end w920300.v468098.w167928
