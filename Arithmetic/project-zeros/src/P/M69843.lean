module

public import P.M17872
public import P.M52190
public import P.M23067
public import P.M91135
public import P.M83524
public import P.M07368
public import P.M70014
public import P.M43979
public import P.M52460
public import P.M12678
public import P.M38826
public import P.M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

set_option maxHeartbeats 800000 in
theorem w706686 (hS : w883580.w416668) : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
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
    1 ≤ Fintype.card σ →
    ∀ (ζ : ∀ α, w551197 w sc (q α) (w858600 h η (w716736 A f) α))
      (ζ' : ∀ α, w551197 w sc (e.w342685 a q α) (w858600 h η (w352927 e h η lam A f) α)),
    (∀ α, w648824.w464626 (ζ α)) → (∀ α, w648824.w464626 (ζ' α)) →
      w623087 (e.w066707 hH.inj wi t R'' hH.w117456 (w889322.v361912 fun α => (ζ α).tow889322)) (w889322.v361912 fun α => (ζ' α).tow889322)
        (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) + o₁ sc) := by
  obtain ⟨c₁, hA⟩ := w069246.w960377 hS
  obtain ⟨c₂, hN⟩ := w069246.w612942 hS
  refine ⟨c₁ + 8 * c₂ + 1000, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl w776805 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE w421401 w394628
    hSup w462405 hR1 w043364 hfl w229801 hlo w908310 w636501 w783296 w721523 hUT hM1 ζ ζ' hζ hζ'
  have hT := hE.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have down : ∀ c' : ℕ, c' ≤ c₁ + 8 * c₂ + 1000 →
      w579524 c' Θ sc h η (Fintype.card σ) ∧ sc.T ^ c' ≤ (t : ℝ) ∧
      (∀ α, zc + c' * Real.log sc.T ≤ Real.log (q α) ∧ zc + c' * Real.log sc.T ≤ Real.log (e.w342685 a q α) ∧
        Real.log (q α) ≤ z ∧ Real.log (e.w342685 a q α) ≤ z) ∧
      (∀ α, ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) ∧
        ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (e.w342685 a q α)) ∧
      (∀ α, 20 * Θ + c' * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) := by
    intro c' hc'
    have w005232 : (c' : ℝ) * Real.log sc.T ≤ ((c₁ + 8 * c₂ + 1000 : ℕ) : ℝ) * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc') w154330
    refine ⟨w579524.mono hc' hE, (pow_le_pow_right₀ w857782 hc').trans w421401, fun α => ?_, fun α => ?_, fun α => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hfl α
      exact ⟨by linarith, by linarith, h3, h4⟩
    · obtain ⟨h1, h2⟩ := w636501 α
      exact ⟨by linarith, by linarith⟩
    · linarith [w721523 α]
  obtain ⟨w400209, w902941, w133685, w177668, w519188⟩ := down c₁ (by omega)
  have w914168 := hA hH w400209 w902941 w394628 hSup w462405 hR1 w043364 w133685 w229801 hlo w908310 w177668 w783296 w519188 hUT ζ hζ
  obtain ⟨w238992, w870312, w193468, w614963, w186833⟩ := down c₂ (by omega)
  have w271105 := hN hH w238992 w870312 w394628 hSup w462405 hR1 w043364 w193468 w229801 hlo w908310 w614963 w783296 w186833 hUT hM1 ζ hζ
  have w800207 : (2 : ℝ) ≤ Real.log sc.T := by
    have he1 := Real.exp_one_lt_d9
    have w441559 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have w166399 : Real.exp 2 ≤ sc.T := by
      have : Real.exp 2 ≤ 9 := by rw [w441559]; nlinarith [Real.exp_pos 1]
      exact this.trans (le_trans (by norm_num : (9 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)).trans hT.1))
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) w166399
  have w155282 : (2 : ℝ) ≤ Θ := w800207.trans hE.w943696
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w731313 := hE.w412723
  have w691000 : (1 : ℝ) ≤ Hn := by
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by have := hH.w354613; omega⟩
    exact le_trans (by exact_mod_cast h1) h2
  have w675788 : 0 ≤ Real.log Hn := Real.log_nonneg w691000
  have w458178 : 0 < η := hE.w890138
  have w387727 : η ≤ 1 := hE.w551512.trans (Real.rpow_le_one_of_one_le_of_nonpos w650868 (neg_nonpos.2 (Nat.cast_nonneg _)))
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w845218 : 0 ≤ ϖ := hH.w230822
  have w646646 : (0 : ℝ) ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have w452405 : ∀ α, (e.w342685 a q α : ℝ) ≤ 2 * q α := fun α => by
    exact_mod_cast w433350.w359228 e hH.w256299 q α
  have w480655 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have w700505 : ∀ α, (1 : ℝ) ≤ e.w342685 a q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (e.w342685 a q α))
  obtain ⟨Q, w880091⟩ : ∃ Q : σ → ℕ, Q = fun α => ⌈max (Real.exp lo) ((e.w342685 a q α : ℝ) * sc.T ^ 10)⌉₊ := ⟨_, rfl⟩
  have w388882 : ∀ α, 1 ≤ max (Real.exp lo) ((e.w342685 a q α : ℝ) * sc.T ^ 10) := fun α =>
    le_max_of_le_right (one_le_mul_of_one_le_of_one_le (w700505 α) (one_le_pow₀ w857782))
  have w546741 : ∀ α, max (Real.exp lo) ((e.w342685 a q α : ℝ) * sc.T ^ 10) ≤ Q α := fun α => by
    rw [w880091]; exact Nat.le_ceil _
  have w997735 : ∀ α, (Q α : ℝ) < max (Real.exp lo) ((e.w342685 a q α : ℝ) * sc.T ^ 10) + 1 := fun α => by
    rw [w880091]; exact Nat.ceil_lt_add_one (by linarith [w388882 α])
  have w332728 : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [w388882 α, w546741 α]
  haveI : ∀ α, NeZero (Q α) := fun α => ⟨fun h0 => by have := w332728 α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have hQ : ∀ α, (e.w342685 a q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => (le_max_right _ _).trans (w546741 α)
  have w328297 : ∀ α, lo ≤ Real.log (Q α) := fun α => by
    calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos lo) ((le_max_left _ _).trans (w546741 α))
  have w127002 : ∀ α, Real.log (Q α) ≤ U - Real.log Hn - 20 * Real.log sc.T := fun α => by
    have w667311 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have w040100 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have w747348 : 2 * Real.exp lo ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * Real.exp lo = Real.exp (Real.log 2 + lo) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have w583709 : 2 * ((e.w342685 a q α : ℝ) * sc.T ^ 10) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * ((e.w342685 a q α : ℝ) * sc.T ^ 10) ≤ 4 * (q α : ℝ) * sc.T ^ 10 := by
            nlinarith [w452405 α, pow_pos w404670 10]
        _ = Real.exp (Real.log 4 + Real.log (q α) + Real.log (sc.T ^ 10)) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (w480655 α),
              Real.exp_log (pow_pos w404670 10)]
        _ ≤ _ := by
            apply Real.exp_le_exp.2
            rw [Real.log_pow]
            push_cast
            linarith [w908310 α]
    have w810668 : 2 * max (Real.exp lo) ((e.w342685 a q α : ℝ) * sc.T ^ 10) ≤
        Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; exact max_le w747348 w583709
    have w462446 : (Q α : ℝ) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      linarith [w997735 α, w388882 α]
    calc Real.log (Q α) ≤ Real.log (Real.exp (U - Real.log Hn - 20 * Real.log sc.T)) :=
          Real.log_le_log (w332728 α) w462446
      _ = _ := Real.log_exp _
  have w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    linarith [w127002 α]
  have w275744 : ∀ α, w.w514595 sc (Q α) (w858600 h η (w352927 e h η lam A f) α) := fun α =>
    Classical.choice ((hSup (w352927 e h η lam A f α) (w904072 hH α)).1 (Q α) (w328297 α)
      (by linarith [w127002 α]))
  have w591824 : ∀ α, w081091 sc.n (w858600 h η (w352927 e h η lam A f) α)
      (w858600 h η (w352927 e h η lam A f) α) ≤ Θ := fun α => by
    have w722820 : 1 ≤ sc.Y := by linarith [sc.w581903]
    have hs : ∀ j μ, (w858600 h η (w352927 e h η lam A f) α) j μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun j μ hj =>
      ⟨((w275744 α).supp j μ hj).1, lt_of_lt_of_le ((w275744 α).supp j μ hj).2 sc.w498222⟩
    exact (w957713 (w275744 α).w321324.1 (w275744 α).le_one w722820 hs).trans hE.w848283
  have hgp : ∀ α, w081091 sc.n (w858600 h η (w352927 e h η lam A f) α)
      (w858600 h η (w352927 e h η lam A f) α) ≤ Θ ^ 2 := fun α => (w591824 α).trans (by nlinarith)
  have w912953 : (∑ α, w081091 sc.n (w858600 h η (w352927 e h η lam A f) α)
      (w858600 h η (w352927 e h η lam A f) α)) ≤ Θ ^ 2 * (Fintype.card σ : ℝ) := by
    calc _ ≤ ∑ _α : σ, Θ ^ 2 := Finset.sum_le_sum fun α _ => hgp α
      _ = Θ ^ 2 * (Fintype.card σ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsG : Real.sqrt (∑ α, w081091 sc.n (w858600 h η (w352927 e h η lam A f) α)
      (w858600 h η (w352927 e h η lam A f) α)) ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    calc _ ≤ Real.sqrt (Θ ^ 2 * (Fintype.card σ : ℝ)) := Real.sqrt_le_sqrt w912953
      _ = Θ * Real.sqrt (Fintype.card σ : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg Θ), Real.sqrt_sq (by linarith)]
  have w462571 : ∀ n : ℕ, n ≠ 0 → n ≤ c₁ + 8 * c₂ + 1000 → Θ ≤ sc.T ^ ((n : ℝ)⁻¹) := fun n hn hnc =>
    w433350.w896474 w650868 hn hnc w731313
  have w671688 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := w462571 1000 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have w428898 : Θ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have := w462571 8 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ Θ ^ c₂ := one_le_pow₀ w650868
  have w331214 : Θ ^ c₂ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have w376869 : (Θ ^ c₂) ^ 8 ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ w650868 (by omega)).trans w731313
    have := w433350.w896474 (c := 8) (n := 8) hP1 (by norm_num) le_rfl w376869
    rw [one_div]; exact_mod_cast this
  have w306891 : (6 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have w911673 : (6 : ℝ) ^ 16 ≤ sc.T :=
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (6 : ℝ) ≤ 10) 16).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 16 ≤ 5000))).trans hT.1
    have := w433350.w896474 (c := 16) (n := 16) (by norm_num : (1 : ℝ) ≤ 6) (by norm_num) le_rfl w911673
    rw [one_div]; exact_mod_cast this
  have w630804 : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have w394474 : (Fintype.card σ : ℝ) ≤ (sc.T ^ (1 / 16 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
      exact hE.w219237.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
    calc Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt ((sc.T ^ (1 / 16 : ℝ)) ^ 2) := Real.sqrt_le_sqrt w394474
      _ = sc.T ^ (1 / 16 : ℝ) := Real.sqrt_sq (by positivity)
  have w216720 : sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) * sc.T ^ (1 / 16 : ℝ) = sc.T ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add w404670, ← Real.rpow_add w404670]; norm_num
  have w944431 : sc.T ^ (1 / 4 : ℝ) * sc.T ^ (1 / 4 : ℝ) = sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add w404670]; norm_num
  have w769102 : (2 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : sc.T ^ (1 / 16 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    linarith
  have w116903 : 0 < o₁ sc := Real.rpow_pos_of_pos w404670 _
  have w122121 : o₁ sc ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have hce : w648824.w729643 sc ≤ o₁ sc := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w278894 : 0 ≤ w648824.w729643 sc := (Real.rpow_pos_of_pos w404670 _).le
  have w463283 : (Fintype.card σ : ℝ) / sc.T ≤ o₁ sc ^ 2 := by
    have h1 : (Fintype.card σ : ℝ) / sc.T ≤ sc.T ^ (1 / 1000 - 1 : ℝ) := by
      rw [Real.rpow_sub w404670, Real.rpow_one]
      exact div_le_div_of_nonneg_right hE.w219237 w404670.le
    have h2 : o₁ sc ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 5) * 2) := by
      unfold o₁ w648824.v670591; rw [Real.rpow_mul w404670.le, Real.rpow_two]
    rw [h2]; exact h1.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have w318659 : ϖ ≤ 4 := by
    have w632629 : 0 < J := by linarith [hH.w144903]
    have hl : Real.log J ≤ J := (Real.log_le_sub_one_of_pos w632629).trans (by linarith)
    have w754179 : ϖ ^ 2 ≤ 10 := by
      rw [hH.w788387, div_le_iff₀ w632629]; nlinarith
    nlinarith only [w754179, hH.w230822]
  set s := Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) with hs
  have hs0 : 0 ≤ s := add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg w458178.le _)) (Real.sqrt_nonneg _)
  have w122819 : s ≤ 4 := by
    have a1 : Real.sqrt ϖ ≤ 2 := (Real.sqrt_le_sqrt w318659).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num))
    have a2 : η ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one w458178.le w387727 (by norm_num)
    have a3 : Real.sqrt (o₁ sc) ≤ 1 := (Real.sqrt_le_sqrt w122121).trans_eq Real.sqrt_one
    linarith
  have w479070 : ϖ ≤ s ^ 2 := by
    have : ϖ = Real.sqrt ϖ ^ 2 := (Real.sq_sqrt hH.w230822).symm
    have h0 : Real.sqrt ϖ ≤ s := by
      have := Real.rpow_nonneg w458178.le (1 / 4 : ℝ); have := Real.sqrt_nonneg (o₁ sc); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg ϖ]
  have w887682 : Real.sqrt η ≤ s ^ 2 := by
    have h4 : Real.sqrt η = (η ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w458178.le, Real.sqrt_eq_rpow]; norm_num
    have h0 : η ^ (1 / 4 : ℝ) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.sqrt_nonneg (o₁ sc); linarith
    rw [h4]; nlinarith only [h0, Real.rpow_nonneg w458178.le (1 / 4 : ℝ)]
  have w936555 : o₁ sc ≤ s ^ 2 := by
    have : o₁ sc = Real.sqrt (o₁ sc) ^ 2 := (Real.sq_sqrt w116903.le).symm
    have h0 : Real.sqrt (o₁ sc) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.rpow_nonneg w458178.le (1 / 4 : ℝ); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg (o₁ sc)]
  set e₀ := Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) with w776060
  have w966046 : 0 ≤ ϖ + Real.sqrt η + o₁ sc := add_nonneg (add_nonneg w845218 (Real.sqrt_nonneg _)) w116903.le
  have w848723 : 0 ≤ e₀ := mul_nonneg (mul_nonneg (by linarith) w966046) (Real.sqrt_nonneg _)
  have w836312 : e₀ ≤ 3 * Θ ^ c₂ * s ^ 2 * Real.sqrt (Fintype.card σ : ℝ) := by
    rw [w776060]
    have : ϖ + Real.sqrt η + o₁ sc ≤ 3 * s ^ 2 := by linarith
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ Θ ^ c₂ * (3 * s ^ 2) * Real.sqrt (Fintype.card σ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have w400071 : e₀ ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : ϖ + Real.sqrt η + o₁ sc ≤ 6 := by
      have : Real.sqrt η ≤ 1 := (Real.sqrt_le_sqrt w387727).trans_eq Real.sqrt_one
      linarith
    rw [w776060, ← w216720]
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ sc.T ^ (1 / 8 : ℝ) * 6 * sc.T ^ (1 / 16 : ℝ) :=
          mul_le_mul (mul_le_mul w331214 this w966046 (by positivity)) w630804 (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by gcongr
  have hy : ∀ X : w131897 → ∀ α, ZMod (e.w342685 a q α), w369767 X →
      w225675 ((e.w066707 hH.inj wi t R'' hH.w117456 (w889322.v361912 fun α => (ζ α).tow889322)).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := w271105 X hX
    have h3 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
      rw [← w216720]
      have w846488 : (1 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by linarith
      calc Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) w846488
    rw [← w944431]
    have h4 := mul_le_mul_of_nonneg_right w769102 (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ))
    linarith [hsG]
  have w752278 := w648824.w670113 (p := w858600 h η (w352927 e h η lam A f)) hT hE.w219237 (w219439 := Θ) w650868 w671688
    hgp (e.w066707 hH.inj wi t R'' hH.w117456 (w889322.v361912 fun α => (ζ α).tow889322)) w914168 hy w848723 w400071 w271105 hQ
    (fun α => ⟨w328297 α, w127002 α⟩) w869645 w275744 hζ'
  refine fun X hX => (w752278 X hX).trans ?_
  have hδ : Θ * Real.sqrt η + 3 * o₁ sc + w648824.w729643 sc ≤ 5 * Θ * s ^ 2 := by
    have : Θ * Real.sqrt η ≤ Θ * s ^ 2 := mul_le_mul_of_nonneg_left w887682 (by linarith)
    have : o₁ sc ≤ Θ * s ^ 2 := le_trans w936555 (le_mul_of_one_le_left (sq_nonneg s) w650868)
    linarith
  have hc : (Θ ^ c₂) ^ 2 * Θ ^ 10 ≤ Θ ^ (2 * (c₁ + 8 * c₂ + 1000)) := by
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ w650868 (by omega)
  exact w433350.w785592 w155282 hP1 hs0 w122819 w646646 w116903.le w848723 w836312 hsG hδ w463283 hc

end w920300.w502244
