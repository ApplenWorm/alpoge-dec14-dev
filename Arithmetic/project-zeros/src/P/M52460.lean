module

public import P.M17872
public import P.M23067
public import P.M91135
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w579524.mono {c c' : ℕ} {Θ : ℝ} {sc : w816080} {h η : ℝ} {M : ℕ} (hc : c ≤ c') (hE : w579524 c' Θ sc h η M) :
    w579524 c Θ sc h η M := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.w350050.1
  have w754179 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have w957931 : (10 : ℝ) ≤ sc.T := w754179.trans hT
  have w857782 : 1 ≤ sc.T := le_trans (by norm_num) w957931
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by norm_num) w957931
  have w828013 : Real.exp 1 ≤ sc.T := (Real.exp_one_lt_d9.trans (by norm_num)).le.trans w957931
  have hΘ : 1 ≤ Θ := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) w828013
    rw [Real.log_exp] at h1
    exact h1.trans hE.w943696
  have hh : 1 ≤ h := (one_le_pow₀ w857782).trans hE.w935568
  have w646872 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh w857782
  have hG : 1 ≤ sc.G := (one_le_pow₀ w646872).trans hE.w919198
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos w404670 c) (pow_le_pow_right₀ w857782 hc)
  refine ⟨hE.w350050, ?_, hE.w669941, ?_, ?_, hE.w537392, ?_, hE.w272391, ?_, ?_, ?_, hE.w219237, hE.w890138, ?_, hE.w943696,
    hE.w767261, hE.w848283, hE.w835297, ?_⟩
  · exact hE.w174030.trans hinv
  · exact (pow_le_pow_right₀ w646872 hc).trans hE.w406919
  · exact (pow_le_pow_right₀ w646872 hc).trans hE.w659948
  · intro P hP
    obtain ⟨h1, h2⟩ := hE.thin P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith only [hinv]) (Nat.cast_nonneg _))⟩
  · exact (pow_le_pow_right₀ w646872 hc).trans hE.w919198
  · exact (pow_le_pow_right₀ hΘ hc).trans hE.w412723
  · exact (pow_le_pow_right₀ w857782 hc).trans hE.w935568
  · exact hE.w551512.trans (Real.rpow_le_rpow_of_exponent_le hΘ (neg_le_neg (Nat.cast_le.2 hc)))
  · exact (pow_le_pow_right₀ hG hc).trans hE.w694232

theorem v568754.w884142 {w : w883580.w178017} {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {P P' : σ → w189047} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (hP : P = P')
    (s : v568754 w sc h η P q D R o ε) : ∃ s' : v568754 w sc h η P' q D R o ε, s'.y = s.y := by
  subst hP
  exact ⟨s, rfl⟩

theorem w332475.mono {w : w883580.w178017} {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (hU : U ≤ U')
    (hS : w332475 w sc h η m k₀ k₁ lo U' zc) : w332475 w sc h η m k₀ k₁ lo U zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ hlo hU' => h1 Q hlo (hU'.trans hU), fun q _ hz hU' => h2 q hz (hU'.trans hU)⟩

theorem w890259 {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : w889322 w (Box q)} {lo U U' δ : ℝ}
    (hU : U' ≤ U) (h : w648824.w974681 sc p y lo U δ) : w648824.w974681 sc p y lo U' δ := by
  intro Q _ hQ w463900 J
  exact h Q hQ (fun α => ⟨(w463900 α).1, (w463900 α).2.trans hU⟩) J

theorem w997574 {N : ℕ} {Y : ℝ} (hN : ∃ j : ℕ, N = 2 ^ j) (hY : 1 ≤ Y) (w381300 : Y ≤ N) :
    ∃ d : ℕ, d ∣ N ∧ (∃ i : ℕ, d = 2 ^ i) ∧ Y * d ≤ N ∧ (N : ℝ) ≤ 2 * Y * d := by
  obtain ⟨j, rfl⟩ := hN
  classical
  have w988195 : Y ≤ (2 : ℝ) ^ j := by exact_mod_cast w381300
  have hex : ∃ k : ℕ, Y ≤ (2 : ℝ) ^ k := ⟨j, w988195⟩
  set k := Nat.find hex with hk
  have w245841 : Y ≤ (2 : ℝ) ^ k := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex w988195
  have w053627 : (2 : ℝ) ^ k ≤ 2 * Y := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, pow_zero]
      linarith
    · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hlt : ¬ Y ≤ (2 : ℝ) ^ k' := Nat.find_min hex (by omega)
      push_neg at hlt
      rw [hk', pow_succ]
      linarith
  have hsplit : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (j - k) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' hkj]
  refine ⟨2 ^ (j - k), pow_dvd_pow 2 (Nat.sub_le j k), ⟨j - k, rfl⟩, ?_, ?_⟩
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right w245841 (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right w053627 (by positivity)

theorem w531379 {σ : Type} {P : σ → w189047} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (hP : ∀ α, (P α).v364617 m k₀ k₁) (α : σ) :
    (w161837 θ P α).v364617 m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => tsub_le_tsub_right (h1 k hab) θ, fun j k => tsub_le_self.trans (h2 j k),
    fun j k hj => by simp [w161837, h3 j k hj], fun j k w713276 => h4 j k ?_⟩
  intro h0
  apply w713276
  simp [w161837, h0]

theorem v568754.mono {w : w883580.w178017} {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → w189047}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε D' R' o' ε' : ℝ} (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o')
    (hε : ε ≤ ε') (s : v568754 w sc h η P q D R o ε) : ∃ s' : v568754 w sc h η P q D' R' o' ε', s'.y = s.y := by
  exact ⟨⟨s.ζ, s.good, s.y, w975957 s.rat hR hD ho, fun X hX =>
    (s.w305471 X hX).trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩, rfl⟩

theorem w004620 {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : w889322 w (Box q)} {lo U U' δ δ' : ℝ}
    (hU : U' ≤ U) (hδ : δ ≤ δ') (h : w648824.w974681 sc p y lo U δ) : w648824.w974681 sc p y lo U' δ' := by
  intro Q _ hQ w463900 J
  exact w920300.v477383.w879698 (h Q hQ (fun α => ⟨(w463900 α).1, (w463900 α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

theorem w254918 {σ Pl w776805 : Type} [Fintype σ] [Fintype Pl] {sc : w816080} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {e : w561867 Pl w776805 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {a k c c' : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0} (hc : c ≤ c')
    (hΘ : 1 ≤ Θ) (w605702 : 0 ≤ lam) (hε : 0 ≤ ε) (hϖ : 0 ≤ ϖ) (hh : 0 ≤ h) :
    w107891 sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t ≤ w107891 sc h η m k₀ k₁ e f A a k c' Θ lam ε ϖ t := by
  unfold w107891
  have hT : 100 ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have ho : 0 ≤ o₁ sc := by
    unfold o₁ w648824.v670591
    exact Real.rpow_nonneg w404670.le _
  have w932457 : 0 ≤ η ^ (1 / 4 : ℝ) := by
    rcases le_or_gt 0 η with h0 | h0
    · exact Real.rpow_nonneg h0 _
    · rw [Real.rpow_def_of_neg h0]
      refine mul_nonneg (Real.exp_pos _).le (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).le <;> linarith [Real.pi_pos]
  have hs1 := Real.sqrt_nonneg ϖ
  have w344415 := Real.sqrt_nonneg (o₁ sc)
  have w874173 := Real.sqrt_nonneg (k * lam * h * ϖ)
  have ht : (0 : ℝ) ≤ t := t.2
  have hr : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg w404670.le _
  have hm1 := mul_nonneg w605702 (show 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) by linarith)
  have w304552 := mul_nonneg (add_nonneg w605702 hh) hr
  have hB : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by linarith
  have w731313 : Θ ^ c ≤ Θ ^ c' := pow_le_pow_right₀ hΘ hc
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w731313 (Nat.cast_nonneg (Fintype.card σ))) hB
  linarith

theorem w061547 {sc : w816080} (hT : w648824.w841544 sc) {w480636 : ℝ} (h : w480636 ≤ (sc.T)⁻¹) : 300 * w480636 ≤ o₁ sc := by
  have w857782 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w754179 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have w957931 : (10 : ℝ) ≤ sc.T := w754179.trans w857782
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by norm_num) w957931
  have w362398 : 1 ≤ sc.T := le_trans (by norm_num) w957931
  have w572717 : (90000 : ℝ) ≤ sc.T :=
    (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5 ≤ 5000))).trans w857782
  have hsq : (300 : ℝ) ≤ Real.sqrt sc.T := by nlinarith only [Real.sq_sqrt w404670.le, Real.sqrt_nonneg sc.T, w572717]
  have h1 : (300 : ℝ) ≤ sc.T ^ ((242 : ℝ) / 243) := by
    rw [Real.sqrt_eq_rpow] at hsq
    exact hsq.trans (Real.rpow_le_rpow_of_exponent_le w362398 (by norm_num))
  have h2 : o₁ sc = sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹ := by
    unfold o₁ w648824.v670591
    rw [← Real.rpow_neg_one, ← Real.rpow_add w404670]
    norm_num
  calc 300 * w480636 ≤ 300 * sc.T⁻¹ := by linarith only [h]
    _ ≤ sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹  := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 w404670.le)
    _ = o₁ sc := h2.symm
end w920300.w502244
