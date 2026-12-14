module

public import P.M00699
public import P.M67811
public import P.M07971
public import P.M97561
public import P.M52460

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

set_option maxHeartbeats 800000 in
theorem w872962 (hH : w416668) : ∃ w269188 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ, ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → w189047} {m : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (∀ α, (f α : ℝ) * Real.log 2 ≤ w743383) → 0 ≤ ε → ε ≤ 1 → (∀ α, (P α).v364617 m 0 (w771498.w355499 η)) →
    (∀ α, 5 * sc.n ≤ f α) → Θ ^ 2 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    v568754 w sc h η P (fun α => 2 ^ f α) D R o ε →
    Nonempty (v568754 w sc h η (fun p : Fin N × σ => P p.2) (fun p : Fin N × σ => 2 ^ f p.2) (N * D + h)
      (sc.n * Real.sqrt (N * Fintype.card σ)) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)) := by
  obtain ⟨cm, w954675⟩ := w502244.w027044
  obtain ⟨w833587, C₁, w915899, -, Hn⟩ := w880529 hH
  obtain ⟨w956120, C₂, w357067⟩ := w954998 hH
  obtain ⟨w725936, w810378⟩ := w707852 (cm + 200)
  refine ⟨max w833587 (max w956120 w725936), max C₁ (max C₂ (cm + 200)), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, w508028⟩ := Hn ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, w013889⟩ := w357067 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, w622802⟩ := w810378 ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ (cm + 201)), ?_⟩
  intro B x w743383 Θ w sc h η σ _ _ _ P m f D R o ε N hx hS w221876 w199998 hD0 w706330 w116903 w939206 hmn hf hε0 w316566 hP w044520 w854617 w690640
    w452441 s
  have hc1 : c₁ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₁ c₂).trans (le_max_left _ _)
  have w009678 : c₂ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₁ c₂).trans (le_max_left _ _)
  have hc3 : c₃ ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_left c₃ _).trans (le_max_right _ _)
  have w148024 : cm + 201 ≤ max (max c₁ c₂) (max c₃ (cm + 201)) := (le_max_right c₃ _).trans (le_max_right _ _)
  have w821773 : C₁ ≤ max C₁ (max C₂ (cm + 200)) := le_max_left _ _
  have w221389 : C₂ ≤ max C₁ (max C₂ (cm + 200)) := (le_max_left _ _).trans (le_max_right _ _)
  have w234689 : cm + 200 ≤ max C₁ (max C₂ (cm + 200)) := (le_max_right _ _).trans (le_max_right _ _)
  have hSn := w456370.mono hx hc1 w821773 le_rfl hS
  have w961691 := w456370.mono hx w009678 w221389 le_rfl hS
  have w430589 := w456370.mono hx hc3 w234689 le_rfl hS
  obtain ⟨w350050, he, -, -, -, env, rat, w032394, w671688, w112154⟩ := w622802 hx w430589
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w262360 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w281608 : Real.log sc.T ≤ w743383 := env.w943696
  have w285456 : (100 : ℝ) ≤ Θ := hS.step.ge
  have w304192 : (100 : ℝ) ≤ w743383 := hS.w625377
  have w101576 : w743383 ≤ Θ := hS.w183412
  have w812362 : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have hn2 : 2 ≤ sc.n := hS.step.w917391
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w910656 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
  have w150177 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 2000 : ℝ) ≤ 1 by norm_num)
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    w671688.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have w778637 : Θ ^ (cm + 200) ≤ sc.T := hV.trans w910656
  have w883107 : Θ ^ 6 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ w650868 (by omega)
  have w155282 : Θ ^ 2 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ w650868 (by omega)
  have w660882 : 2 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have w754179 : (10 : ℝ) ^ 10 * Θ ≤ Θ ^ 6 := by
    have h5 : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) w285456 5
    have w911673 := mul_le_mul_of_nonneg_right h5 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have w619423 : ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ≤ Θ ^ (cm + 200) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ w650868 (by omega)
    push_cast at h1
    have h4 := mul_le_mul_of_nonneg_right (h1.le.trans h2) (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hV4 : 4 * Θ ^ (cm + 200) ≤ sc.T := by
    have h1 : Θ ^ (cm + 200 + 1) ≤ Θ ^ (max (max c₁ c₂) (max c₃ (cm + 201))) := pow_le_pow_right₀ w650868 w148024
    have h2 := hS.step.pow_le
    rw [pow_succ] at h1
    have h3 := mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ Θ) (by positivity : (0 : ℝ) ≤ Θ ^ (cm + 200))
    linarith
  have w721042 : ((cm : ℝ) + 100) * w743383 + 30 * Real.log sc.T ≤ Θ ^ (cm + 200) := by
    have := mul_le_mul_of_nonneg_left w101576 (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 130)
    linarith
  obtain ⟨sup, w100591⟩ := w013889 (w := w) (U := ((cm : ℝ) + 100) * w743383 + 30 * Real.log sc.T) hx w961691 hmn (by linarith)
  have hlq : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := fun α => by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have w904699 : ∀ α, 5 * (sc.n : ℝ) * Real.log 2 ≤ Real.log ((2 ^ f α : ℕ) : ℝ) := fun α => by
    rw [hlq]
    have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast w044520 α
    exact mul_le_mul_of_nonneg_right this (Real.log_nonneg (by norm_num))
  have hqz : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ w743383 := fun α => by rw [hlq]; exact hf α
  have w747603 : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) ≤ Θ := fun α => (hqz α).trans w101576
  have w717674 : (Fintype.card σ : ℝ) * w743383 ≤ Θ ^ 2 := by
    have := mul_le_mul w812362 w101576 (by linarith) (by linarith)
    linarith
  have w401600 : (Fintype.card σ : ℝ) * w743383 ≤ sc.T ^ (1 / 1000 : ℝ) := w717674.trans (w155282.trans hV)
  have w414016 : sc.T ≤ sc.T ^ 2 := by
    have := mul_le_mul_of_nonneg_left w857782 w404670.le
    linarith
  have w532320 : (10 : ℝ) ^ 10 * Θ ≤ sc.T := w754179.trans (w883107.trans w778637)
  have w767044 : 0 < h := lt_of_lt_of_le (pow_pos w404670 _) w112154
  have w868476 : D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (w532320.trans w414016) w767044.le
    have := mul_le_mul_of_nonneg_right w706330 (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have w271105 : (N : ℝ) ≤ sc.T := w690640.trans w150177
  have w801319 : N * D ≤ h * sc.T ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul w271105 w706330 hD0 w404670.le
    have h2 := mul_le_mul_of_nonneg_left w532320 (mul_nonneg w404670.le w767044.le)
    have h3 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 10 ^ 10)
    linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have w672386 : 0 ≤ (cm : ℝ) * w743383 := by positivity
  have w145931 := mul_le_mul_of_nonneg_left w281608 (Nat.cast_nonneg cm : (0 : ℝ) ≤ cm)
  have w981415 : (sc.n : ℝ) * Real.log sc.Y ≤ w743383 := hS.w370372
  have w651696 : R ^ 2 ≤ N := (pow_le_pow_left₀ w221876 w199998 2).trans w854617
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hb1 : 1 ≤ Real.sqrt (Fintype.card σ) := Real.one_le_sqrt.mpr hσ1
  have w563615 : 1 ≤ (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o := by
    have := one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg (sc.n : ℝ)] :
      (1 : ℝ) ≤ Real.sqrt sc.n + ε + 1) hb1
    linarith
  have w254702 := w508028 (q := fun α => 2 ^ f α) hx hSn hmn hP w747603 w116903 w939206 hε0 s
  have w681963 : sc.e ≤ (sc.T ^ cm)⁻¹ := he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 (by omega)))
  obtain ⟨s', -, -⟩ := w954675 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0) (k₁ := w771498.w355499 η)
    (lo := 3 * sc.n * Real.log sc.Y) (U := ((cm : ℝ) + 100) * w743383) (zc := 5 * sc.n * Real.log 2) (z := w743383)
    (σ := σ) (P := P) (q := fun α => 2 ^ f α) (D := D) (R := R) (o := o) (ε := ε) (S := h * sc.T ^ 2)
    (S₁ := sc.T) (w480636 := sc.T⁻¹) N (ν := (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ)) w350050 w681963 sup hP w904699
    hqz (by linarith) w401600 rat (by linarith) (w401600.trans w910656) w868476
    (fun α => by have := hqz α; linarith) (by linarith) w100591 (by linarith) (by exact_mod_cast hN1) w271105
    w801319 w651696 w563615 (by exact_mod_cast hσ1) s w254702
  have w702144 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) w404670.ne']
    linarith [hS.hT]
  have hD' : N * D + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ N * D + h := by
    have w911673 : sc.T ^ 6 ≤ sc.T ^ (cm + 200) := pow_le_pow_right₀ w857782 (by omega)
    have h7 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have w376869 : sc.T ^ 5 * sc.T = sc.T ^ 6 := by ring
    linarith
  have w735436 : o ≤ 1 := w939206.trans (Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num))
  have hR' : 10 * Real.sqrt N * ((Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1) *
      Real.log sc.T ≤ sc.n * Real.sqrt (N * Fintype.card σ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg N)]
    have w316028 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hn2
    have w158765 : Real.sqrt sc.n ^ 2 = sc.n := Real.sq_sqrt (by positivity)
    have ha0 : 0 ≤ Real.sqrt sc.n := Real.sqrt_nonneg _
    have w350689 : 1 ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by linarith)
    have w073567 : 100 * Real.log sc.T ≤ Real.sqrt sc.n := (le_abs_self _).trans (Real.abs_le_sqrt w452441)
    have w055743 : 0 ≤ Real.sqrt (Fintype.card σ) := Real.sqrt_nonneg _
    have w595136 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have w567088 := mul_le_mul_of_nonneg_right w316566 w055743
    have w671714 : (Real.sqrt sc.n + ε + 1) * Real.sqrt (Fintype.card σ) + o + 1 ≤
        (Real.sqrt sc.n + 4) * Real.sqrt (Fintype.card σ) := by linarith
    have w578897 := mul_le_mul_of_nonneg_left w073567 ha0
    have w053627 := mul_le_mul_of_nonneg_left w350689 ha0
    have w036682 : 10 * (Real.sqrt sc.n + 4) * Real.log sc.T ≤ sc.n := by linarith
    have h1 := mul_le_mul_of_nonneg_right w671714 w262360
    have h2 := mul_le_mul_of_nonneg_left w036682 w055743
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10)) w595136
    have h4 := mul_le_mul_of_nonneg_left h2 w595136
    linarith
  have ho' : Real.sqrt N * o + 1 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have : 1 / sc.T ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    linarith
  have hε' : ε + w502244.o₁ sc ≤ ε + η := by
    have w620640 : w648824.v670591 sc 5 ≤ w648824.v670591 sc 9 := by
      unfold w648824.v670591
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    have h0 : 0 ≤ w648824.v670591 sc 9 := by unfold w648824.v670591; positivity
    have h1 : (1 : ℝ) ≤ Θ ^ (cm + 200) := one_le_pow₀ w650868
    have h2 := mul_le_mul_of_nonneg_right h1 h0
    unfold w502244.o₁
    linarith
  obtain ⟨s'', -⟩ := v568754.mono hD' hR' ho' hε' s'
  exact ⟨s''⟩

end w920300.v468098.w167928
