module

public import P.M17872
public import P.M52190
public import P.M23067
public import P.M91135
public import P.M06229
public import P.M45275
public import P.M52460
public import P.M60352
public import P.M67785
public import P.M22007

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w069246

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

private theorem v504964 {sc : w816080} (hT : w648824.w841544 sc) {M t : ℝ} (w742135 : 0 ≤ M)
    (hM : M ≤ sc.T ^ (1 / 1000 : ℝ) + 3) (ht : sc.T ≤ t) :
    w648824.v670591 sc 1 + 100 * (M / sc.T) + 100 / t ≤ o₁ sc := by
  have w404670 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) w404670
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w404670
  set s := sc.T ^ ((1 / 3 : ℝ) ^ 5) with hs
  have w533691 : 0 < s := Real.rpow_pos_of_pos w735590 _
  have w524611 : sc.T = s ^ (243 : ℕ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le]; norm_num
  have w037412 : w648824.v670591 sc 1 = s⁻¹ ^ (81 : ℕ) := by
    rw [inv_pow, hs, ← Real.rpow_natCast, ← Real.rpow_mul w735590.le, ← Real.rpow_neg w735590.le, w648824.v670591]; norm_num
  have ho : o₁ sc = s⁻¹ := by
    rw [o₁, w648824.v670591, Real.rpow_neg w735590.le]
  have w659897 : 10 ≤ s := by
    by_contra hlt
    push Not at hlt
    have h1 : s ^ 243 < (10 : ℝ) ^ 243 := pow_lt_pow_left₀ hlt w533691.le (by norm_num)
    have h2 : (10 : ℝ) ^ 243 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : sc.T < 10 ^ 5000 := by rw [w524611]; exact h1.trans_le h2
    exact absurd w404670 (not_le.mpr h3)
  have hMs : M ≤ 2 * s := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ s := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    linarith
  set u := s⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr w533691
  have hu1 : u ≤ 1 / 10 := by
    rw [hu, one_div]; exact inv_anti₀ (by norm_num) w659897
  have w905690 : s * u = 1 := mul_inv_cancel₀ w533691.ne'
  have w000959 : sc.T⁻¹ = u ^ 243 := by rw [w524611, hu, inv_pow]
  have w463283 : M / sc.T ≤ 2 * u ^ 242 := by
    rw [div_eq_mul_inv, w000959]
    calc M * u ^ 243 ≤ (2 * s) * u ^ 243 := by gcongr
      _ = 2 * ((s * u) * u ^ 242) := by ring
      _ = 2 * u ^ 242 := by rw [w905690, one_mul]
  have htT : 100 / t ≤ 100 * u ^ 243 := by
    rw [← w000959, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) w735590 ht
  have hu2 : u ^ 2 ≤ 1 / 100 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 / 1000 := by nlinarith
  have a1 : u ^ 80 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a2 : u ^ 241 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a3 : u ^ 242 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have e1 : u ^ 81 = u * u ^ 80 := by ring
  have e2 : u ^ 242 = u * u ^ 241 := by ring
  have w694113 : u ^ 243 = u * u ^ 242 := by ring
  have w747348 : u * u ^ 80 ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (a1.trans hu2) hu0.le
  have w583709 : u * u ^ 241 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a2.trans hu3) hu0.le
  have w462446 : u * u ^ 242 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a3.trans hu3) hu0.le
  rw [w037412, ho]
  nlinarith

theorem w960377 (hS : w883580.w416668) : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : v724991 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    w579524 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    w332475 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → w206157 a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.w342685 a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.w342685 a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.w342685 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, w551197 w sc (q α) (w858600 h η (w716736 A f) α)), (∀ α, w648824.w464626 (ζ α)) →
      w648824.w974681 sc (w858600 h η (w352927 e h η lam A f))
        (e.w066707 hH.inj wi t R'' hH.w117456 (w889322.v361912 fun α => (ζ α).tow889322)) lo
        (U - Real.log Hn - 20 * Real.log sc.T) (Θ * Real.sqrt η + 3 * o₁ sc) := by
  obtain ⟨c₀, w800715⟩ := w124386
  refine ⟨c₀ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl w776805 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE w421401 w394628 hSup
    w462405 hR1 w043364 hq w229801 hlo w908310 w017495 w783296 w080981 hUT ζ hζ
  have w076856 : w579524 c₀ Θ sc h η (Fintype.card σ) := w579524.mono (Nat.le_succ c₀) hE
  have w889606 : w648824.w841544 sc := hE.w350050
  have w404670 : (10 : ℝ) ^ 5000 ≤ sc.T := w889606.1
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) w404670
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w404670
  have w957931 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) w404670
  clear w404670
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w846707 : sc.T ^ c₀ ≤ (t : ℝ) := (pow_le_pow_right₀ w857782 (Nat.le_succ c₀)).trans w421401
  have htT : sc.T ≤ (t : ℝ) := by
    have := pow_le_pow_right₀ w857782 (Nat.succ_le_succ (Nat.zero_le c₀))
    rw [pow_one] at this
    exact this.trans w421401
  have w217079 : (0 : ℝ) < t := lt_of_lt_of_le w735590 htT
  have hz : ∀ α, Real.log (q α) ≤ z := fun α => (hq α).2.2.1
  have hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.w219237
  have hG : sc.T ≤ sc.G := sc.w935568
  have hrange : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have w463283 : (Fintype.card σ : ℝ) ≤ sc.G := by
      refine hM.trans (le_trans ?_ hG)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
        _ = sc.T := Real.rpow_one _
    have w833019 : 10 ≤ sc.G := le_trans w957931 hG
    have w626430 : (10 : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) w833019 3
    have h5 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ sc.G ^ 5 := by
      have w736210 : (0 : ℝ) ≤ sc.G := le_trans (by norm_num) w833019
      have w121071 : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left w463283 w736210
      have w633919 : (10 : ℝ) * 10 ≤ sc.G * sc.G := mul_le_mul w833019 w833019 (by norm_num) w736210
      have w234552 : Real.sqrt (Fintype.card σ) ≤ sc.G :=
        Real.sqrt_le_iff.mpr ⟨w736210, by nlinarith⟩
      have w817782 : Real.log sc.T ≤ sc.G := by
        have := Real.log_le_sub_one_of_pos w735590
        linarith
      have w264636 : 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ 60 * (sc.G * sc.G) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul w234552 w817782 w154330 w736210) (by norm_num)
      have w534712 : (sc.G * sc.G) * 10 ^ 3 ≤ (sc.G * sc.G) * sc.G ^ 3 :=
        mul_le_mul_of_nonneg_left w626430 (mul_nonneg w736210 w736210)
      have : sc.G ^ 5 = (sc.G * sc.G) * sc.G ^ 3 := by ring
      linarith only [w121071, w633919, w264636, w534712, this]
    refine h5.trans ?_
    rw [le_div_iff₀ w217079]
    nlinarith
  have w833458 : ∀ v, w790130 (e.v049779 (ν v) (w889322.v361912 fun α => (ζ α).tow889322)) ((R'' : ℝ) / t)
      (((Fintype.card σ : ℝ) + 3) / sc.T) := fun v =>
    w920300.v468098.w963775.w186290 (w638687 e ζ hζ (ν v) w889606 hM) hrange
  have w726839 : w648824.w974681 sc (w858600 h η (w716736 A f)) (w889322.v361912 fun α => (ζ α).tow889322) lo U (w648824.v670591 sc 1) := by
    intro Q _ hQq w328297 w353905
    have key : ∀ α, Le (w648824.w549808 (Q α) (q α)) (w353905 α).tow223076.tow889322 (ζ α).tow889322 (w648824.v670591 sc 1) := by
      intro α
      have hc0 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr w735590
      have w307765 : Q α ≠ 0 := NeZero.ne _
      have : NeZero (Q α * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero w307765 (pow_ne_zero _ hc0.ne')⟩
      have w933922 : (1 : ℝ) ≤ ⌈sc.T⌉₊ := by exact_mod_cast hc0
      have w527565 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
        have := Nat.ceil_lt_add_one w735590.le
        linarith
      have w332728 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero w307765
      have w797581 : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) = Real.log (Q α) + 10 * Real.log ⌈sc.T⌉₊ := by
        push_cast
        rw [Real.log_mul w332728.ne' (by positivity), Real.log_pow]
        norm_num
      have w987620 : 0 ≤ Real.log (⌈sc.T⌉₊ : ℝ) := Real.log_nonneg w933922
      have w846386 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
        rw [← Real.log_mul (by norm_num) w735590.ne']
        exact Real.log_le_log (by linarith) w527565
      have w203211 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
      have w409239 := w328297 α
      have w251192 : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
        rw [w797581]; nlinarith
      have w778875 : lo ≤ Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        rw [w797581]; nlinarith
      have w328581 := ((hSup (w716736 A f α) (hH.ok α)).1 (Q α * ⌈sc.T⌉₊ ^ 10) w778875 w251192).some
      have w205058 : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w735590.le (Nat.le_ceil _) 10) w332728.le
      exact w648824.w719659 (fun _ _ => le_rfl) (w353905 α) (w353905 α) w205058 (w251192.trans hUT) w328581 (hζ α) (hQq α)
        (by linarith [w409239.2]) w889606
    have hpi := w920300.v477383.w361091 key
    have hsq : Real.sqrt (∑ _α : σ, w648824.v670591 sc 1 ^ 2) = w648824.v670591 sc 1 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (show (0 : ℝ) ≤ w648824.v670591 sc 1 from Real.rpow_nonneg w735590.le _), mul_comm]
    rw [hsq] at hpi
    exact hpi
  have w966771 := w800715 (R' := R'') (o' := ((Fintype.card σ : ℝ) + 3) / sc.T) (δ := w648824.v670591 sc 1) hH w076856 w846707 w394628 hSup w462405 hz
    w229801 hlo hUT w908310 (w889322.v361912 fun α => (ζ α).tow889322) w833458 w726839
  refine w004620 le_rfl ?_ w966771
  have := v504964 w889606 (M := (Fintype.card σ : ℝ) + 3) (by positivity) (by linarith [hM]) htT
  linarith

end w920300.w502244.w069246
