module
public import P.M34784
public import P.M67811
public import P.M00699
public import P.M23354
public import P.M66593
public import P.M18009
public import P.M94480
public import P.M59365
public import P.M23067
public import P.M00916
public import P.M67785
public import P.M52460
public import P.M45359
public import P.M45381
public import P.M82514
public import P.M68454
public import P.M27949
public import P.M41591

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

def w003557 (w335936 : ℕ) (w296332 C₁ C₂ C₃ C₄ : ℝ) : ℕ :=
  4 * (⌈|w296332| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1) ^ 2 + w335936 + 100

set_option maxHeartbeats 800000 in
theorem w662927 (hH : w416668) : ∃ (w269188 C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ,
    ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ} {eq eq₁ e' e₂ : ℕ} {D R o ν w007838 U δ δ₁ : ℝ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card (w386538 Φ β r)) → v037641 h η β r k₀ →
    (w021946 β r : ℝ) ≤ w743383 → 1 / β ≤ w743383 → Real.exp (-(k₀ * η)) ≤ w743383 →
    ∀ s : v599355.w737879 w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) w914655 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ w743383 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * w007838 → w007838 ≤ Θ →
    e' + 3 * w021946 β r + 2 * sc.n ≤ eq → e₂ + 2 * w021946 β r + 2 * sc.n ≤ eq₁ → e₂ + 2 * sc.n ≤ e' →
    r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₂ * Real.log 2 →
    ∃ u : w564646 w sc h η β r Φ w914655 k₀ e' e₂
        ((∑ l, (w398373 β r l : ℝ)) * D + C * h * Fintype.card (w386538 Φ β r) * w288658 β r * (w007838 + 1))
        (Θ ^ 6) (Θ * o + sc.T ^ (-(9 / 10 : ℝ))) (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹
        (3 * sc.n * Real.log sc.Y) (U - 3 * Θ) (δ + Real.sqrt η) (8 * δ₁ + Real.sqrt η),
      3 * sc.n * Real.log sc.Y ≤ e' * Real.log 2 → ∀ ζ : ∀ α : Φ × Fin (r + 1), w551197 w sc (2 ^ eq) ((w914655 α).w321324 h η),
        (∀ α, w648824.w464626 (ζ α)) → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        w623087 s.y (w889322.v361912 fun α => (ζ α).tow889322) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        ∀ J' : ∀ x : w386538 Φ β r, w.w514595 sc (2 ^ e') ((w459410 (β := β) h η w914655 x).w321324 h η),
          w623087 u.u (w889322.v361912 fun x => (J' x).tow223076.tow889322)
            ((C * ε + Real.sqrt η) * Real.sqrt (Fintype.card (w386538 Φ β r))) := by
  classical
  obtain ⟨w335936, w296332, C₁, C₂, C₃, C₄, hM⟩ := w663550
  obtain ⟨w546564, w793076, hS⟩ := w520694 hH
  obtain ⟨w506345, hF⟩ := w707852 (max (max w335936 w793076) 100)
  refine ⟨max w506345 w546564, max (max w335936 w793076) 100, 9 * |C₁| + |C₃| + 2,
    by have := abs_nonneg C₁; have := abs_nonneg C₃; linarith, fun ce hce => ?_⟩
  obtain ⟨cF, hcF⟩ := hF ce (le_trans (le_max_left _ _) hce)
  obtain ⟨cS, w234599⟩ := hS ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max cF cS) (w003557 w335936 w296332 C₁ C₂ C₃ C₄), ?_⟩
  intro B x w743383 Θ w sc h η β r Φ _ _ _ w914655 k₀ eq eq₁ e' e₂ D R o ν w007838 U δ δ₁ hx hSt hN w076686 hβ hX s w721042 w315701 w221876 w199998
    hD0 w398151 w116903 w939206 hrn heq w522544 hδ1 w189869 w375702 w221587 w557827 w592360 he1 w441559 w166399 w908112
  have w997077 := hSt.mono hx (le_trans (le_max_left cF cS) (le_max_left _ _)) le_rfl le_rfl
  obtain ⟨w889606, -, -, w352372, w726002, w556666, w181890, w032394, w671688, -⟩ := hcF hx w997077
  have w980452 := hSt.mono hx (le_trans (le_max_right cF cS) (le_max_left _ _))
    (le_trans (le_max_right w335936 w793076) (le_max_left _ 100)) le_rfl
  obtain ⟨hsup, -⟩ := w234599 hx w980452 hN.w721048 hX hrn (le_refl (sc.T ^ (1 / 1000 : ℝ)))
  set c := max (max cF cS) (w003557 w335936 w296332 C₁ C₂ C₃ C₄) with w839225
  have w877290 : 100 ≤ c := le_trans (by unfold w003557; omega) (le_max_right _ _)
  set w216463 : ℝ := ((⌈|w296332| + |C₁| + |C₂| + |C₃| + |C₄|⌉₊ + 1 : ℕ) : ℝ) with w854993
  have w390072 : |w296332| + |C₁| + |C₂| + |C₃| + |C₄| ≤ w216463 := by
    rw [w854993]; push_cast; linarith [Nat.le_ceil (|w296332| + |C₁| + |C₂| + |C₃| + |C₄|)]
  have w463578 : 1 ≤ w216463 := by rw [w854993]; exact_mod_cast Nat.le_add_left 1 _
  have w982931 : 4 * w216463 ^ 2 + 100 ≤ (c : ℝ) := by
    have h2 : ((w003557 w335936 w296332 C₁ C₂ C₃ C₄ : ℕ) : ℝ) ≤ c := by exact_mod_cast le_max_right _ _
    rw [w854993]; unfold w003557 at h2; push_cast at h2 ⊢; linarith [Nat.cast_nonneg (α := ℝ) w335936]
  have w624850 : |w296332| ≤ w216463 := by linarith [abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₁ : |C₁| ≤ w216463 := by linarith [abs_nonneg w296332, abs_nonneg C₂, abs_nonneg C₃, abs_nonneg C₄]
  have hC₂ : |C₂| ≤ w216463 := by linarith [abs_nonneg w296332, abs_nonneg C₁, abs_nonneg C₃, abs_nonneg C₄]
  have w512983 : |C₃| ≤ w216463 := by linarith [abs_nonneg w296332, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₄]
  have w538917 : |C₄| ≤ w216463 := by linarith [abs_nonneg w296332, abs_nonneg C₁, abs_nonneg C₂, abs_nonneg C₃]
  have w879478 : (100 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) w889606.1
  have w735590 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w291766 : 0 < w743383 := by linarith [hSt.w625377]
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [hSt.w625377, hSt.w183412]
  have w877053 : η * w743383 ^ 100 ≤ 1 := by
    have h1 := hSt.w551512
    rw [Real.rpow_neg w291766.le, Real.rpow_natCast] at h1
    have hp : 0 < w743383 ^ (max (max w335936 w793076) 100) := by positivity
    have h3 : η * w743383 ^ (max (max w335936 w793076) 100) ≤ 1 := by
      calc η * w743383 ^ (max (max w335936 w793076) 100) ≤ (w743383 ^ (max (max w335936 w793076) 100))⁻¹ * w743383 ^ (max (max w335936 w793076) 100) :=
            mul_le_mul_of_nonneg_right h1 hp.le
        _ = 1 := inv_mul_cancel₀ hp.ne'
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hSt.w625377]) (le_max_right _ _))
      hSt.w890138.le) h3
  have b : w777880.Base sc.T h sc.Y w743383 Θ η (sc.T ^ (1 / 100000 : ℝ)) c w216463 sc.n :=
    { w487912 := w879478, w284802 := rfl
      w712866 := le_trans (pow_le_pow_right₀ w857782 w877290) hSt.w370779.w712866
      w005310 := w352372.trans w726002, w625377 := hSt.w625377, w183412 := hSt.w183412
      w138282 := le_trans (pow_le_pow_right₀ w650868 (le_max_right _ _)) (by convert w671688 using 2; norm_num)
      cn := hSt.w731378, w370372 := hSt.w370372, w587033 := w982931, w178812 := w463578, w917391 := hSt.step.w917391, w890138 := hSt.w890138
      w410341 := w877053, w345504 := w556666.w835297 }
  have w450995 : ((10 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast w877290
    push_cast; linarith
  have w589096 : ((20 : ℕ) : ℝ) ≤ c := by
    have : (100 : ℝ) ≤ c := by exact_mod_cast w877290
    push_cast; linarith
  have w527126 : (w335936 : ℝ) ≤ c := by exact_mod_cast (le_trans (by unfold w003557; omega) (le_max_right _ _) : w335936 ≤ c)
  have w753805 : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have w146931 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  have hρ : ((w288658 β r : ℕ) : ℝ) = (w021946 β r : ℝ) + 2 * r := by unfold w288658; push_cast; ring
  have w931902 : (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hM' : (Fintype.card (w386538 Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((w021946 β r : ℝ) + 1) := by
    simp only [w386538, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w771716 : (Fintype.card (w386538 Φ β r) : ℝ) ≤ Θ := by exact_mod_cast hSt.step.names
  have hMM' : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ (Fintype.card (w386538 Φ β r) : ℝ) := by
    rw [hM']; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have w812362 : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ Θ := hMM'.trans w771716
  have w141982 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have w333658 : (0 : ℝ) ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w122121 : o ≤ 1 := w939206.trans (Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num))
  obtain ⟨w666438, hS₁, w653026, w600184⟩ := b.v818318 w221876 w199998 w116903 w122121 w146931 w076686 hr1 w753805 w931902 w812362 w333658 heq w624850 hρ

  set A := w841399 h * w288658 β r * (w296332 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * (eq * Real.log 2) + 1) *
      Real.log sc.T) * (w021946 β r + 1) + w296332 * Real.sqrt (w021946 β r + 1) * (o + 1)) + 2 with w948971
  have w010422 : A ≤ 7 / 5 * h * ((w288658 β r : ℕ) : ℝ) * (12 * w216463 * Θ ^ 4) + 2 := by
    have h0 : 0 ≤ w841399 h * ((w288658 β r : ℕ) : ℝ) :=
      mul_nonneg (by unfold w841399; linarith [b.w398418]) (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left w666438 h0
    rw [w948971]; unfold w841399 at this ⊢; linarith
  obtain ⟨w391274, w939802⟩ := b.v227764 w653026 w600184 w010422
  have w378662 := b.w660734 w653026 w600184 w146931 w076686 hD0 w398151
  have w669285 : ∀ k : ℕ, ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := fun k => by push_cast; rfl
  have w684969 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := fun k => by rw [w669285, Real.log_pow]
  have w231900 : (w021946 β r : ℝ) + 1 ≤ (2 : ℝ) ^ w021946 β r := by
    have : w021946 β r + 1 ≤ 2 ^ w021946 β r := (w021946 β r).lt_two_pow_self
    exact_mod_cast this
  have h4 : (4 : ℝ) ^ w021946 β r = 2 ^ (2 * w021946 β r) := by rw [pow_mul]; norm_num
  have hq : (4 : ℝ) ^ w021946 β r * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 * ((2 ^ e' : ℕ) : ℝ) ≤ ((2 ^ eq : ℕ) : ℝ) := by
    rw [w669285, w669285, h4]
    have w754179 := b.w362903 w450995
    calc (2 : ℝ) ^ (2 * w021946 β r) * ((w021946 β r : ℝ) + 1) * sc.T ^ 10 * 2 ^ e'
        ≤ 2 ^ (2 * w021946 β r) * 2 ^ w021946 β r * 2 ^ (2 * sc.n) * 2 ^ e' := by gcongr
      _ = 2 ^ (2 * w021946 β r + w021946 β r + 2 * sc.n + e') := by rw [pow_add, pow_add, pow_add]
      _ ≤ 2 ^ eq := pow_le_pow_right₀ (by norm_num) (by omega)
  have w097701 : sc.T ^ w296332 ≤ ((2 ^ e' : ℕ) : ℝ) := by rw [w669285]; exact b.w726619 w624850 (by omega)
  have hz : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ eq * Real.log 2 := (w684969 eq).le
  have hn2 : 2 ≤ sc.n := hSt.step.w917391
  have w733524 : (4 : ℝ) ≤ eq := by exact_mod_cast (by omega : 4 ≤ eq)
  have w922698 : (1 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul w733524 w141982 (by norm_num) (by positivity)
    linarith
  have w379563 : (r : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₂ : ℕ) : ℝ) := by
    rw [w684969]; exact w908112
  have hq₂ : (4 : ℝ) ^ w021946 β r * sc.T ^ w335936 * ((2 ^ e₂ : ℕ) : ℝ) ≤ ((2 ^ eq₁ : ℕ) : ℝ) := by
    rw [w669285, w669285, h4]
    have hc := b.w362903 w527126
    calc (2 : ℝ) ^ (2 * w021946 β r) * sc.T ^ w335936 * 2 ^ e₂ ≤ 2 ^ (2 * w021946 β r) * 2 ^ (2 * sc.n) * 2 ^ e₂ := by
          gcongr
      _ = 2 ^ (2 * w021946 β r + 2 * sc.n + e₂) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ eq₁ := pow_le_pow_right₀ (by norm_num) (by omega)
  have w271792 : ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 20 ≤ ((2 ^ e' : ℕ) : ℝ) := by
    rw [w669285, w669285]
    have w739633 := b.w362903 w589096
    calc (2 : ℝ) ^ e₂ * sc.T ^ 20 ≤ 2 ^ e₂ * 2 ^ (2 * sc.n) := by gcongr
      _ = 2 ^ (e₂ + 2 * sc.n) := by rw [pow_add]
      _ ≤ 2 ^ e' := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hP1, hP2⟩ := b.w581635 (Nat.cast_nonneg (Fintype.card (w386538 Φ β r))) w771716 w333658 heq
  have w641307 : Real.log (∏ _x : w386538 Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, w684969]; exact hP1
  have w112554 : Real.log (∏ _x : w386538 Φ β r, (((2 ^ eq : ℕ) : ℕ) : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, w684969]; exact hP2
  obtain ⟨hN1, hN2, w360284, w880662, w443466, w579747, w743545⟩ := b.w654594 w721042 w315701 heq w771716
  have w106278 : w111917 w335936 w743383 w sc h η β r Φ k₀ (eq * Real.log 2) (3 * sc.n * Real.log sc.Y) U
      (3 * sc.n * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ)) (r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
      δ δ₁ o (sc.T ^ (-(1 / 2 : ℝ))) (sc.T ^ (1 / 100 : ℝ)) :=
    { env := w579524.mono (le_trans (le_max_left _ _) (le_max_left _ _)) w556666
      w776342 := w076686, w687568 := heq, w419725 := hX, w146718 := hβ, r_le := hrn, w746093 := hsup
      w241194 := le_rfl, w546014 := hN1, w211571 := hN2, w716809 := le_rfl, w883062 := w360284, w107826 := w880662
      w898879 := w443466, card_le := w579747, w788589 := w743545, w832733 := w522544, w983140 := w189869
      w690389 := w116903, w270443 := Real.rpow_nonneg w735590.le _, w715459 := Real.rpow_nonneg w735590.le _ }
  have H := fun ε : ℝ => hM (q' := 2 ^ e') (Θ := w743383) (q₂ := 2 ^ e₂) (ε := ε) (w097933 := h * sc.T ^ 2) (S₁ := sc.T)
    (w480636 := sc.T⁻¹) (z := eq * Real.log 2) (R₀ := ⌈A⌉₊)
    hN w889606 s hq w097701 w181890 hz w922698 (Nat.le_ceil _) w939802 hS₁ w378662 w221876 w857782 w106278 (by linarith)
    w379563 hq₂ w271792 w641307 w112554
  obtain ⟨w775088, w245098, w726839, -, w974735⟩ := H 0
  have w908241 : w648824.v670591 sc 7 ≤ w648824.v670591 sc 9 := by
    unfold w648824.v670591; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w018547 : w648824.v670591 sc 8 ≤ w648824.v670591 sc 9 := by
    unfold w648824.v670591; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w577607 : 0 ≤ w648824.v670591 sc 7 := by unfold w648824.v670591; exact Real.rpow_nonneg w735590.le _
  have w959355 : 0 ≤ w648824.v670591 sc 8 := by unfold w648824.v670591; exact Real.rpow_nonneg w735590.le _
  have w665094 : 0 ≤ w648824.v670591 sc 9 := by unfold w648824.v670591; exact Real.rpow_nonneg w735590.le _
  have w004267 : Θ ^ 100 * w648824.v670591 sc 9 ≤ η :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w650868 (le_max_right _ _)) w665094) w032394
  have w210393 : ((⌈A⌉₊ : ℕ) : ℝ) = 0 ∨ 1 ≤ ((⌈A⌉₊ : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos ⌈A⌉₊ with h0 | h0
    · left; rw [h0]; simp
    · right; exact_mod_cast h0
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have w244452 := b.v319926 (a := w841399 h) (C₃ := C₃) rfl w653026 w600184 hM' w931902 w221587 w557827 w116903 w122121 w146931 w076686 w210393 w391274 w939802 hC₁
  have hrange := b.w450001 (a := w841399 h) rfl w653026 w600184 w391274 w146931 w076686 w116903 w122121 hC₁
  have w682593 := b.w703772 (a := w841399 h) rfl w653026 w146931 w076686 w116903 hC₁
  have w402639 := b.w445085 hC₂ w076686
  have w237441 := b.w956034 hC₂ w004267 w908241 w577607 hr0 w753805 w146931 w076686 w116903 w939206
  have w296318 := b.w692394 w538917 w004267 w018547 w959355 hr0 w753805 w146931 w076686 w116903 w939206
  refine ⟨{ u := w655082 h (2 ^ e') ⌈A⌉₊ (v640107 (β := β) s.y)
            rat := w975957 w775088 hrange (by linarith only [w244452]) w682593
            mod := w132258 w245098 le_rfl (b.w964956 (a := w841399 h) rfl w653026)
            abv := w004620 (by linarith only [w402639]) (by linarith only [w237441]) w726839
            upper := fun ζ hζ => w879698 (w974735 ζ hζ) (mul_le_mul_of_nonneg_right
              (by unfold w883580.w001460; linarith only [w296318]) (Real.sqrt_nonneg _)) }, ?_⟩
  intro hlo ζ hζ ε hε0 w316566 w752278 J'
  have w112801 : ∀ α, (w914655 α).v364617 r k₀ (w517947 η) := fun α => w817777 hN (s.w575426 α) (s.w153901 α) (s.w695988 α)
  have w814939 : 0 ≤ Real.log 2 := by linarith
  have w480566 : (e' : ℝ) * Real.log 2 ≤ eq * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : e' ≤ eq)) w814939
  obtain ⟨w908310, w127002⟩ := b.w310956 heq
  have w806686 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ eq : ℕ) : ℝ) := by rw [w684969]; linarith
  have w759440 : Real.log ((2 ^ eq : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [w684969]; exact w908310
  have h2n : (0 : ℝ) ≤ 2 * (sc.n : ℝ) * Real.log 2 := by positivity
  have w824960 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [w684969]; push_cast; linarith
  have w931402 : Real.log ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [w684969]; push_cast; linarith
  have w071167 : ((2 ^ eq : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ (eq + 2 * sc.n) : ℕ) : ℝ) := by
    rw [w669285, w669285, pow_add]
    exact mul_le_mul_of_nonneg_left (b.w362903 w450995) (by positivity)
  set J : ∀ α, w.w514595 sc (2 ^ eq) ((w914655 α).w321324 h η) := fun α =>
    Classical.choice ((hsup _ (w112801 α)).1 (2 ^ eq) w806686 w759440) with w513829
  have hnα : ∀ α, w623087 (ζ α).tow889322 (J α).tow223076.tow889322 (2 / sc.T) := by
    intro α
    obtain ⟨w529600, w964087, -⟩ := w648824.w985539 w889606 w759440 (J α)
    rw [← w964087]
    exact w648824.w831460 w071167 w931402 (Classical.choice ((hsup _ (w112801 α)).1 (2 ^ (eq + 2 * sc.n)) w824960 w931402)) (ζ α) w529600
  have hpi := w623087.v361912 hnα
  have hsq : Real.sqrt (∑ _α : Φ × Fin (r + 1), (2 / sc.T) ^ 2) =
      2 / sc.T * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (by positivity), mul_comm]
  have w456160 : w623087 s.y (w889322.v361912 fun α => (J α).tow223076.tow889322)
      ((ε + 2 / sc.T) * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := by
    intro X hX
    have h1 := w752278 X hX
    have h2 := hpi X hX
    rw [hsq] at h2
    rw [add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have w166180 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * ((2 ^ e' : ℕ) : ℝ) := by
    rw [w669285]; exact b.w364844 hSt.w370779.w669941 hlo
  have hfin := (H (ε + 2 / sc.T)).2.2.2.1 w806686 w166180 J w456160 J'
  have hm : 1 ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) := Real.one_le_sqrt.mpr (w931902.trans hMM')
  have w491196 : |C₃| ≤ 9 * |C₁| + |C₃| + 2 := by linarith [abs_nonneg C₁]
  have w700477 := b.w036505 (a := w841399 h) (ρ := (w288658 β r : ℝ)) w512983 w004267 w908241 w577607 hr0 w753805 w146931 w076686 w116903 w939206 rfl w653026 hε0 hm w491196
  exact fun X hX => (hfin X hX).trans w700477

end w920300.v468098.w167928
