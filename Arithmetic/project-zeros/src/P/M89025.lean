module
public import P.M14122

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w665743.w904927
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.w665743

theorem w408935 (f : ℤ → ℕ) (k' m : ℕ) (k₀ k₁ : ℤ) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → k₀ ≤ k ∧ k < k₁) : (w189047.w225257 fun k => f k - k').v364617 m k₀ k₁ := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hj => ?_⟩
  · simp only [w189047.w225257]
    split_ifs <;> (simp; try omega)
  · simp only [w189047.w225257]
    split_ifs <;> simp
  · have := hm k
    simp only [w189047.w225257]
    split_ifs with h1
    · omega
    · rfl
  · apply hs k
    intro h0
    apply hj
    simp [w189047.w225257, h0]

theorem w411178 {η : ℝ} (hη : 0 < η) {Λ : Type} {f : Λ → ℤ → ℕ} (hW : w875043 η f) (t : Λ)
    (k : ℤ) (hk : f t k ≠ 0) : 0 ≤ k ∧ k < w355499 η := by
  obtain ⟨h0, h1⟩ := hW t k hk
  refine ⟨h0, ?_⟩
  have h2 : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    exact h1
  have h3 : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
    rw [le_div_iff₀ hη]
    exact h2
  have h4 : ((k + 1 : ℤ) : ℝ) ≤ ((⌈Real.log 1.8 / η⌉ : ℤ) : ℝ) := by
    push_cast
    exact h3.trans (Int.le_ceil _)
  have h5 := Int.cast_le.mp h4
  show k < ⌈Real.log 1.8 / η⌉
  omega

theorem w357249 (sc : w816080) : sc.lo ≤ sc.Y := by
  have w713276 : sc.ω.S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have h1 := sc.ω.w654244
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := w713276
  exact (sc.w694196 P hP).1.trans (sc.w694196 P hP).2

theorem w605988 {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  linarith

theorem w079029 {x b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hx1 : 1 ≤ x) (hx2 : 2 + c ≤ x)
    (hx3 : 16 * (b + 2) ^ 2 ≤ x) : (x + 2 + c) * (b + 2) * Real.log x ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hl := w605988 hx0
  have w308160 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hs : 4 * (b + 2) ≤ Real.sqrt x := by
    have h1 : (4 * (b + 2)) ^ 2 ≤ x := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  calc (x + 2 + c) * (b + 2) * Real.log x ≤ (2 * x) * (b + 2) * (2 * Real.sqrt x) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hl w308160 (by positivity)
    _ = x * (4 * (b + 2)) * Real.sqrt x := by ring
    _ ≤ x * Real.sqrt x * Real.sqrt x := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hs hx0.le
    _ = x ^ 2 := by rw [mul_assoc, hsq]; ring

theorem w745737 {x T : ℝ} (hx : 100 ≤ x) (hT : x ^ 6000 ≤ T) :
    x ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 2 ∧ Real.log 2 + 10 * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 2 ∧
      T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have hx0 : 0 < x := by linarith
  have w337249 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w337249.le _
  have w000959 : T = (T ^ (1 / 1000 : ℝ)) ^ 1000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w337249.le]
    norm_num
  set u := T ^ (1 / 1000 : ℝ) with hu
  have w273365 : x ^ 6 ≤ u := by
    have h1 : (x ^ 6) ^ 1000 ≤ u ^ 1000 := by
      rw [← pow_mul, ← w000959]
      exact hT
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have hx3 : (10 : ℝ) ^ 6 ≤ x ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hx 3
    norm_num at this ⊢
    linarith
  have w758776 : x ^ 6 = x ^ 3 * x ^ 3 := by ring
  have w456038 : x ^ 3 ≤ u / 2 := by nlinarith
  have w265392 : 4 ≤ u := by nlinarith
  refine ⟨w456038, ?_, ?_⟩
  · have w573381 : x ^ 3 ≤ Real.sqrt u := by
      have h0 : (x ^ 3) ^ 2 ≤ u := by nlinarith
      have h1 := Real.sqrt_le_sqrt h0
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hlu := w605988 (by linarith : (0 : ℝ) < u)
    have w180663 : Real.log T = 1000 * Real.log u := by
      conv_lhs => rw [w000959]
      rw [Real.log_pow]
      norm_num
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0
    have w667311 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [w180663]
    nlinarith
  · have h1 : u ^ 2 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [← w000959] at h1
    nlinarith

theorem w692039 : Real.log 5 ≤ 2 := by
  have w833991 : (5 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith
  calc Real.log 5 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) w833991
    _ = 2 := Real.log_exp 2

theorem w672958 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) (h η : ℝ) :
    w849085 m (P.w321324 h η) := by
  obtain ⟨hA, h1, hz, -⟩ := hP
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold w189047.w321324
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    exact (Measurable.of_discrete (f := fun k : ℤ => P j (k - 1))).comp hc
  · unfold w189047.w321324
    split_ifs
    · exact h1 _ _
    · exact zero_le_one
  · unfold w189047.w321324
    split_ifs
    · exact hA _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold w189047.w321324
    split_ifs
    · exact hz _ _ hj
    · rfl

def w748173 : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS w430135 : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ w430135 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : w178017) (sc sc' : w816080) (h : ℝ) (k₀ : ℤ), v232698 w430135 B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → w648824.w841544 sc' →
      w864537 ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → w695342 w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ w056248 cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → w875043 η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ w056248 → (2 : ℝ) ^ w056248 ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      w330231 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (w300169 e₀ w056248) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      w992209 w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (w300169 e₀ w056248) E ρ o ε →
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', w849085 n ((w189047.w225257 fun k => g α.1 (k + k₀) - α.2.1).w321324 h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.w514595 sc' Q ((w189047.w225257 fun k => g α.1 k - α.2.1).w321324 (h * Real.exp (-(k₀ * η))) η))) ∧
      (∀ α : Fin N × Fin n × Fin M', r ≤ (α.2.1 : ℕ) →
        ∃ ζ : w551197 w sc' q ((w189047.w225257 fun k => g α.1 k - α.2.1).w321324 (h * Real.exp (-(k₀ * η))) η),
          w648824.w464626 ζ)

theorem w088437 : w748173 := by
  refine ⟨6000, fun c₄ hc₄ A a₄ ce cS w430135 hce w645461 B => ?_⟩
  refine ⟨max (max 100 (2 + (cS : ℝ))) (16 * (max B 0 + 2) ^ 2), ?_⟩
  intro x hx η hη w018422 n hn hnx w sc sc' h k₀ w978939 hk₀ w324407 hn' hT' hY' w681963 w889606 hSE hSup q _ w094685 w423175
    r N M' g e₀ w056248 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM w685318 hg w463900 w220735 w609896 w076856 w400209 w401770 w653026 w116903 w122121 hε0 w316566
    hD hR st
  have w117650 : (100 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxc : 2 + (cS : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxb : 16 * (max B 0 + 2) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have w562718 : 6000 ≤ w430135 := by
    have : c₄ ≤ c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have w240912 : x ^ 6000 ≤ sc.T := (pow_le_pow_right₀ hx1 w562718).trans w978939.w487912
  obtain ⟨w456038, w475049, w303567⟩ := w745737 w117650 w240912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w735590 : 0 < sc.T := by linarith
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg w735590.le _
  have w190203 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hTY : sc.T ≤ sc.Y := by
    have w420040 : (1 : ℝ) ≤ h := (one_le_pow₀ w857782).trans w978939.w712866
    have w646872 : sc.T ≤ h * sc.T := le_mul_of_one_le_left w735590.le w420040
    have w306346 : (1 : ℝ) ≤ h * sc.T := w857782.trans w646872
    calc sc.T ≤ h * sc.T := w646872
      _ ≤ (h * sc.T) ^ w430135 := le_self_pow₀ w306346 (by omega)
      _ ≤ sc.lo := w978939.w406919
      _ ≤ sc.Y := w357249 sc
  have w948685 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log w735590 hTY
  have w804065 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have w873397 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have w790301 : 0 ≤ max B 0 := le_max_right _ _
  have w680858 : Real.log sc.Y ≤ max B 0 * Real.log x :=
    w978939.w771002.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) w804065)
  have w692140 : 0 ≤ Real.log sc.Y := w565757.trans w948685
  have w719159 : (n : ℝ) ≤ x := by
    have h1 : x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact hnx.trans h1
  have hrx : (r : ℝ) ≤ x := (Nat.cast_le.mpr hr).trans w719159
  have hP := w079029 w790301 (Nat.cast_nonneg cS) hx1 hxc hxb
  have w251034 : (cS : ℝ) * Real.log sc.T ≤ cS * (max B 0 * Real.log x) :=
    mul_le_mul_of_nonneg_left (w948685.trans w680858) (Nat.cast_nonneg _)
  have w482950 : 0 ≤ max B 0 * Real.log x := mul_nonneg w790301 w804065
  have w572701 : ((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : ((n : ℝ) + 2) * Real.log sc.Y ≤ (x + 2) * (max B 0 * Real.log x) :=
      mul_le_mul (by linarith) w680858 w692140 (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + 2 * ((x + 2 + cS) * Real.log x) := by ring
    have h2 : 0 ≤ (x + 2 + cS) * Real.log x := mul_nonneg (by linarith) w804065
    linarith
  have h5 := w692039
  have w954404 : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : (r : ℝ) * Real.log 5 ≤ x * 2 :=
      mul_le_mul hrx h5 (Real.log_nonneg (by norm_num)) hx0.le
    have h2 : x * 2 * 1 ≤ x * 2 * Real.log x := mul_le_mul_of_nonneg_left w873397 (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + x * 2 * Real.log x +
          2 * ((2 + cS) * Real.log x) := by ring
    have h3 : 0 ≤ (x + 2) * (max B 0 * Real.log x) := mul_nonneg (by linarith) w482950
    have h4 : 0 ≤ (2 + cS) * Real.log x := mul_nonneg (by linarith) w804065
    linarith
  have hrn : r ≤ sc'.n := hn' ▸ hr
  have w594582 := hSup r hrn (((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4)
    (by rw [hn', hY', hT']) (by rw [hT'])
  have w034648 : ∀ α : Fin N × Fin n × Fin M',
      (w189047.w225257 fun k => g α.1 k - α.2.1).v364617 r 0 (w355499 η) := fun α =>
    w408935 (g α.1) α.2.1 r 0 (w355499 η) (hg α.1) (w411178 hη w685318 α.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT']
    linarith
  · intro α
    have w139286 : (w189047.w225257 fun k => g α.1 (k + k₀) - α.2.1).v364617 n (-k₀) (w355499 η - k₀) :=
      w408935 (fun k => g α.1 (k + k₀)) α.2.1 n (-k₀) (w355499 η - k₀)
        (fun k => (hg α.1 _).trans hr) (fun k hk => by
          have := w411178 hη w685318 α.1 (k + k₀) hk
          omega)
    exact w672958 w139286 h η
  · intro α
    have hQ : NeZero (2 ^ w056248) := ⟨pow_ne_zero _ two_ne_zero⟩
    have w894379 : ((2 ^ w056248 : ℕ) : ℝ) = (2 : ℝ) ^ w056248 := by push_cast; ring
    have w307765 : (0 : ℝ) < (2 : ℝ) ^ w056248 := by positivity
    have w957931 : (0 : ℝ) < sc.T ^ 10 := by positivity
    have w800715 : Real.log q + 10 * Real.log sc.T ≤ Real.log ((2 ^ w056248 : ℕ) : ℝ) := by
      rw [w894379]
      have h1 := Real.log_le_log (mul_pos w190203 w957931) w220735
      rw [Real.log_mul w190203.ne' w957931.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have w974735 : Real.log ((2 ^ w056248 : ℕ) : ℝ) ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
      rw [w894379]
      have h1 := Real.log_le_log w307765 w609896
      rw [Real.log_mul (by positivity) w957931.ne', Real.log_mul (by norm_num) w190203.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have w543441 : Real.log ((2 ^ w056248 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨2 ^ w056248, hQ, ?_, ?_, ?_⟩
    · rw [hT', w894379]
      exact w220735
    · rw [hT']
      exact w543441
    · refine (w594582 _ (w034648 α)).1 (2 ^ w056248) ?_ ?_
      · linarith
      · exact w543441.trans w303567
  · intro α _
    refine (w594582 _ (w034648 α)).2 q ?_ ?_
    · rw [hT']
      exact w954404.trans w094685
    · linarith

end w920300.w665743.w904927
