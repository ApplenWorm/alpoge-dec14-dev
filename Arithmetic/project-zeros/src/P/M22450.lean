module
public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618
public import P.M02184
public import P.M46409
public import P.M73803
public import P.M20950
public import P.M95124
public import P.M52460
public import P.M64490
public import P.M99748
public import P.M23067
public import P.M00916
public import P.M67785
public import P.M31492

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355.w148757.w427327

open Classical

set_option maxHeartbeats 800000 in
theorem w416246 (hH : w416668) (hT : w920300.v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, 0 ≤ A → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (side eq e₁ : ℕ) (D R o ε U δ X : ℝ),
    w665743.w864537 ce c B x sc h → 1 ≤ x → v274379 c Θ sc h η (Fintype.card (G × Fin κ)) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → C ≤ Θ →
    1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → w211475 η m g → Nonempty G →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ → κ = ⌈ε₁⁻¹ ^ 2⌉₊ →
    side ≤ eq + 4 * sc.n → (2 : ℝ) ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ 2 ^ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ 2 ^ eq →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ 2 ^ e₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₁ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α, w189047.wt (w189047.w225257 (g α)) η m 0 (w355499 η)) * (side * Real.log 2) +
      h * Fintype.card (G × Fin κ) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ ε → ε ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    w908784 w sc h η (G × Fin κ) g (2 ^ side) D R o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (w682268 w sc h η ((G × Fin κ) × Fin (r + 1)) (2 ^ eq) (2 ^ e₁)
      (fun α => w476590 r (g α.1) α.2) (fun α => w684653 r η ⌊Real.log ε₁ / η⌋ α.2) (1 / 2) (1 / 2)
      (h * (∑ α : (G × Fin κ) × Fin (r + 1), w189047.wt (w476590 r (g α.1) α.2) η m 0 (w355499 η)) *
          (eq * Real.log 2) +
        C * h * Fintype.card ((G × Fin κ) × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ)))
      (C * Real.sqrt ((m + 1) * Fintype.card ((G × Fin κ) × Fin (r + 1))))
      (C * ε + C * r ^ 2 * o + Θ ^ (-A)) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) (C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + w648824.v670591 sc 9)
      (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T)) := by
  obtain ⟨w956120, C₂, w037789, hK2⟩ := w080899 hH
  obtain ⟨w725936, w053404⟩ := w149711 hH hT
  obtain ⟨w672361, w156710⟩ := w219615 hH hT
  refine ⟨max w956120 (max w725936 w672361), fun ce hce => ?_⟩
  have w869070 : w956120 ≤ ce := le_trans (le_max_left _ _) hce
  have w329507 : w725936 ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have w785382 : w672361 ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  obtain ⟨c₂, w389072⟩ := hK2 ce w869070
  obtain ⟨C₃, w733586, w743172⟩ := w053404 ce w329507
  obtain ⟨C₄, w318686, c₄, w347390⟩ := w156710 ce w785382
  obtain ⟨C', w152917, w246682, w000847⟩ : ∃ C' : ℝ, C₂ ≤ C' ∧ C₃ ≤ C' ∧ C₄ ≤ C' :=
    ⟨max C₂ (max C₃ C₄), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have w320015 : 1 ≤ C' := le_trans w037789 w152917
  refine ⟨3 * C' + 8, by linarith, fun C hC A hA => ?_⟩
  obtain ⟨c₃, w092343⟩ := w743172 A
  refine ⟨8 * (c₂ + c₃ + c₄), fun c hc => ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ side eq e₁ D R o ε U δ X hSE hx hSt w621878 w641282 hr hrm hmn hg hG hε₁ w689116
    w180188 hκ w910240 w462571 w907711 hq' w445750 hq₁ w434895 hR1 w199998 hD0 w432260 hX w348618 w116903 ho hε0 w316566 hδ w721042 w315701 S
  have hΘ : 100 ≤ Θ := hSt.ge
  have w423507 : 0 ≤ Θ := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have w857782 : 1 ≤ sc.T := le_trans (one_le_pow₀ w650868) hSt.pow_le
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) hSE.w712866
  have hη := hSt.w910063
  have w018422 := hSt.w536597
  have w646872 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) w420040
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w154330 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log (by linarith) w646872) hSt.hT
  have w336326 : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hε₁) 2)
  haveI w713276 : Nonempty (G × Fin κ) := by obtain ⟨w586492⟩ := hG; exact ⟨(w586492, ⟨0, w336326⟩)⟩
  have w882835 : (1 : ℝ) ≤ Fintype.card (G × Fin κ) := by exact_mod_cast Fintype.card_pos
  have w352008 : (Fintype.card (G × Fin κ) : ℝ) ≤ Θ := hSt.names
  have hcard : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card (G × Fin κ) * (r + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  have w203211 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w588376 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have w435383 : (3 : ℝ) ^ r ≤ 2 ^ side := by
    have a1 : (1 : ℝ) ≤ 2 ^ eq := one_le_pow₀ (by norm_num)
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
    have w560602 : (0 : ℝ) ≤ 3 ^ r := by positivity
    calc (3 : ℝ) ^ r ≤ 2 ^ eq * 3 ^ r := le_mul_of_one_le_left w560602 a1
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) a3
      _ ≤ 2 ^ side := w462571
  have w317100 : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
  have w156941 : (r : ℝ) ≤ Θ := by
    have a := Real.log_le_log (by positivity) w435383
    rw [Real.log_pow, Real.log_pow] at a
    have b : (r : ℝ) * 1 ≤ r * Real.log 3 := mul_le_mul_of_nonneg_left w317100 (Nat.cast_nonneg r)
    linarith
  have w885210 : C' ≤ Θ := by linarith
  have w248479 : Θ ≤ C' * Θ ^ 7 := by
    have a : Θ ≤ Θ ^ 7 := by
      calc Θ = Θ ^ 1 := (pow_one _).symm
        _ ≤ Θ ^ 7 := pow_le_pow_right₀ w650868 (by norm_num)
    have b : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) w320015
    linarith
  have w684310 : 0 ≤ C' * Θ ^ 7 := by linarith
  have w082824 : C' * Θ ^ 7 ≤ Θ ^ 8 := by
    calc C' * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right w885210 (by positivity)
      _ = Θ ^ 8 := by ring
  have hN2 : ((Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
    rw [hcard]; push_cast
    have a : (Fintype.card (G × Fin κ) : ℝ) * ((r : ℝ) + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul w352008 (by linarith) (by positivity) w423507
    have b : Θ ≤ Θ ^ 2 := le_self_pow₀ w650868 (by norm_num)
    linarith only [a, b]
  have w878374 : ∀ c' : ℕ, 8 * c' ≤ c →
      v274379 c' (C' * Θ ^ 7) sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) := by
    intro c' hc'
    refine ⟨by linarith, ?_, ?_, by linarith [hSt.eta], by linarith [hSt.w370372], by linarith [hSt.hT], hη, w018422,
      hSt.w917391⟩
    · calc (C' * Θ ^ 7) ^ c' ≤ (Θ ^ 8) ^ c' := pow_le_pow_left₀ w684310 w082824 c'
        _ = Θ ^ (8 * c') := by rw [← pow_mul]
        _ ≤ Θ ^ c := pow_le_pow_right₀ w650868 hc'
        _ ≤ sc.T := hSt.pow_le
    · have a : Θ ^ 3 ≤ Θ ^ 7 := pow_le_pow_right₀ w650868 (by norm_num)
      have b : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
          _ = Θ ^ 3 := by ring
      have d : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) w320015
      linarith
  have w311824 : ∀ c' : ℕ, c' ≤ c → w665743.w864537 ce c' B x sc h := fun c' hc' => v468098.v426013.w924820 hx hc' hSE
  have hP0 : 0 ≤ 2 / 5 * h * C' * Θ ^ 6 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (pow_nonneg w423507 6)
  obtain ⟨w007812, w569335, w424376⟩ : ∃ w007812 : ℕ, 2 / 5 * h * C' * Θ ^ 6 ≤ w007812 ∧ (w007812 : ℝ) ≤ 2 / 5 * h * C' * Θ ^ 6 + 1 :=
    ⟨⌈2 / 5 * h * C' * Θ ^ 6⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one hP0).le⟩
  have w881253 : 0 ≤ Real.log ((2 ^ side : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
  have w033978 : Real.log ((2 ^ side : ℕ) : ℝ) ≤ Θ := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; rw [Real.log_pow]; exact w907711
  have hlq : Real.log ((2 ^ side : ℕ) : ℝ) ≤ C' * Θ ^ 7 := le_trans w033978 w248479
  have hrc : ∀ w076845 : ℝ, 1 ≤ w076845 → w076845 ≤ C' →
      w076845 * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log ((2 ^ side : ℕ) : ℝ)) *
          Real.log sc.T) * (2 / 5 * h) ≤ w007812 ∧ (w007812 : ℝ) ≤ 2 / 5 * h * (C' * Θ ^ 7) ^ w076845 := fun w076845 h1 h2 =>
    w903671 h1 h2 hΘ w420040 (Nat.cast_nonneg r) w156941 (by linarith) w199998 (Nat.cast_nonneg _) hN2 w881253 w033978 w565757
      w154330 w569335 w424376
  have w423175 : ((2 ^ eq : ℕ) : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ ((2 ^ side : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; exact w462571
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hc₂ : c₂ ≤ c := by omega
  have hc₃ : c₃ ≤ c := by omega
  have hc₄ : c₄ ≤ c := by omega
  have w327218 : ∀ c' : ℕ, c' ≤ c → (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := fun c' hc' =>
    pow_le_pow_right₀ (le_trans w857782 w646872) hc'
  obtain ⟨w362780, -, w866925, w238325⟩ := w389072 (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) w007812 D R o ε
    U δ (w311824 c₂ hc₂) (w878374 c₂ (by omega)) hr hrm hmn hg w423175 hlq (hrc C₂ w037789 w152917).1 (hrc C₂ w037789 w152917).2 hD0
    w432260 hR1 w713276 w116903 ho hδ hUT S
  have w090578 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ (3 * sc.n)) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (w327218 c₃ hc₃) hY) hq'
    · have : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) eq]
  obtain ⟨w606819, w624566⟩ := w092343 (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) w007812 D R o ε U δ
    (w311824 c₃ hc₃) (w878374 c₃ (by omega)) hr hrm hmn hg hη w018422 w423175 hlq w090578 (hrc C₃ w733586 w246682).1
    (hrc C₃ w733586 w246682).2 hε0 w316566 hD0 w432260 hR1 w713276 w116903 ho hδ w721042 w315701 S
  have w726338 : C₄ ≤ C := by linarith
  have w495827 : (1 : ℝ) ≤ ((κ * r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have w907403 : ((2 ^ e₁ : ℕ) : ℝ) * C₄ ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C₄) * sc.T ^ (2 * c₄) ≤
      ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : C₄ ^ (2 * r) ≤ C ^ (2 * r) := pow_le_pow_left₀ (by linarith) w726338 _
    have a2 : ((κ * r : ℕ) : ℝ) ^ (2 * C₄) ≤ ((κ * r : ℕ) : ℝ) ^ (2 * C) :=
      Real.rpow_le_rpow_of_exponent_le w495827 (by linarith)
    have a3 : sc.T ^ (2 * c₄) ≤ sc.T ^ (2 * c) := pow_le_pow_right₀ w857782 (by omega)
    refine le_trans ?_ w445750
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by positivity)) a2
      (Real.rpow_nonneg (by linarith) _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))) a3
      (by positivity) ?_
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)
  have w036710 : (C₄ / ε₁) ^ (2 * r) * sc.T ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : (C₄ / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
      pow_le_pow_left₀ (div_nonneg (by linarith) hε₁.le) (div_le_div_of_nonneg_right w726338 hε₁.le) _
    refine le_trans (mul_le_mul a1 (pow_le_pow_right₀ w857782 hc₄) (by positivity) ?_) hq₁
    exact pow_nonneg (div_nonneg (by linarith) hε₁.le) _
  have w963803 : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (w327218 c₄ hc₄) hY) w434895
    · have : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) e₁]
  have w835452 := w347390 (C' * Θ ^ 7) B x w sc h η m r G κ g ε₁ (2 ^ side) (2 ^ eq) (2 ^ e₁) w007812 D R o ε U δ
    (w311824 c₄ hc₄) (w878374 c₄ (by omega)) hr hrm hmn hg hη w018422 hG hε₁ w689116 (le_trans w180188 w248479) hκ w423175 hlq w907403
    w036710 w963803 (hrc C₄ w318686 w000847).1 (hrc C₄ w318686 w000847).2 hD0 w432260 hR1 w116903 ho hδ hUT S
  have w494274 : w117493 S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card (G × Fin κ)) :=
    w791862 hη (by linarith) w857782 hg hε0 S
  have w221587 : 0 ≤ w117493 S.st.y := by
    unfold w117493
    split_ifs
    · exact dist_nonneg
    · exact le_refl 0
  have w508348 : (C' * Θ ^ 7) ^ (-A) ≤ Θ ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) w248479 (by linarith)
  have w494859 : 0 ≤ Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1))) := Real.sqrt_nonneg _
  have hro : 0 ≤ (r : ℝ) ^ 2 * o := mul_nonneg (by positivity) w116903
  have w221389 : C₂ ≤ C := by linarith
  have w234689 : C₃ ≤ C := by linarith
  refine ⟨⟨w748150 r S.st.y (2 ^ eq) (Real.toNNReal (2 / 5 * h)) w007812, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine w975957 w362780 ?_ ?_ ?_
    · have a1 : (w007812 : ℝ) / (2 / 5 * h) ≤ C' * Θ ^ 6 + 5 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have a2 : C' * Θ ^ 6 ≤ Θ ^ 7 := by
        calc C' * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right w885210 (by positivity)
          _ = Θ ^ 7 := by ring
      have a3 : Θ ^ 7 + 5 ≤ Θ ^ 8 := by
        have w747348 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
        have w583709 : 1 ≤ Θ ^ 7 := one_le_pow₀ w650868
        have w462446 : Θ ^ 8 = Θ * Θ ^ 7 := by ring
        linarith
      have w560602 : Θ ^ 8 ≤ Θ ^ C := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le w650868 (by push_cast; linarith)
      linarith
    · have w547309 : 0 ≤ ∑ α : G × Fin κ, w189047.wt (w189047.w225257 (g α)) η m 0 (w355499 η) :=
        Finset.sum_nonneg fun α _ => w716387 _ hη.le _ _ _
      have w716797 : (∑ α : (G × Fin κ) × Fin (r + 1), w189047.wt (w476590 r (g α.1) α.2) η m 0 (w355499 η)) =
          ((r : ℝ) + 1) / 2 * ∑ α : G × Fin κ, w189047.wt (w189047.w225257 (g α)) η m 0 (w355499 η) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => w322896 η m r hr (g α) (hg.1 α) 0 (w355499 η)
      have hW : ∑ α : G × Fin κ, w189047.wt (w189047.w225257 (g α)) η m 0 (w355499 η) ≤
          (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
        have hk : (0 : ℤ) ≤ w355499 η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
        have e1 := w100122 hη w018422
        calc ∑ α : G × Fin κ, w189047.wt (w189047.w225257 (g α)) η m 0 (w355499 η) ≤ ∑ _α : G × Fin κ, (sc.n : ℝ) := by
              refine Finset.sum_le_sum fun α _ => ?_
              have a := w765526 (w189047.w225257 (g α))
                (fun j k => by unfold w189047.w225257; split_ifs <;> simp) hη.le m hk
              have b := mul_le_mul_of_nonneg_left
                (by linarith : Real.exp (((w355499 η : ℤ) : ℝ) * η) - 1 ≤ 1) (Nat.cast_nonneg (α := ℝ) m)
              linarith
          _ = (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hs : side * Real.log 2 ≤ eq * Real.log 2 + 4 * sc.n * Real.log 2 := by
        have a : (side : ℝ) ≤ eq + 4 * sc.n := by exact_mod_cast w910240
        have b := mul_le_mul_of_nonneg_right a w203211
        linarith
      have htc : sc.T ^ c₂ ≤ h := le_trans (pow_le_pow_right₀ w857782 hc₂) hSE.w712866
      have w767044 : 0 ≤ h := by linarith
      have w628665 : 0 ≤ C₂ := by linarith
      have w999404 : C₂ + 3 ≤ C := by linarith
      have H := w685474 w767044 w547309 w716797 hW w348618 hs w203211 w588376 hX hr hrn (Nat.cast_nonneg m) hmn w882835
        hε0 w316566 w221587 w494274 w628665 w999404 htc
      refine le_trans H (le_of_eq ?_)
      rw [hcard]; push_cast; ring
    · have := mul_le_mul_of_nonneg_right w221389 hro
      linarith
  · have a1 := w779990 (Nat.cast_nonneg m) w882835 w316566 w494274
    have e2 : Real.sqrt ((m + 1) * (Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) =
        Real.sqrt (m + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      rw [hcard]; push_cast
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [e2]
    have hsr : Real.sqrt (r : ℝ) ≤ Real.sqrt ((r : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have w747348 : Real.sqrt (r : ℝ) * (w117493 S.st.y + 1) ≤
        Real.sqrt ((r : ℝ) + 1) * (3 * Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card (G × Fin κ))) :=
      mul_le_mul hsr a1 (by linarith) (Real.sqrt_nonneg _)
    have w583709 := mul_le_mul_of_nonneg_left w747348 (by linarith : (0 : ℝ) ≤ C₂)
    have w462446 : 0 ≤ Real.sqrt ((m : ℝ) + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      positivity
    have w810668 := mul_le_mul_of_nonneg_right (by linarith : 3 * C₂ ≤ C) w462446
    linarith
  · obtain ⟨ζ, hζ, hn⟩ := w606819
    refine ⟨ζ, hζ, fun w279962 w597482 => le_trans (hn w279962 w597482) ?_⟩
    have c1 : C₃ * ε ≤ C * ε := mul_le_mul_of_nonneg_right w234689 hε0
    have c2 := mul_le_mul_of_nonneg_right w234689 hro
    exact mul_le_mul_of_nonneg_right (by linarith) w494859
  · refine w502244.w004620 ?_ ?_ w624566
    · have a : C₃ * (sc.n : ℝ) ≤ C * sc.n := mul_le_mul_of_nonneg_right w234689 (Nat.cast_nonneg _)
      have b : (c₃ : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc₃) w565757
      linarith
    · have a : C₃ * δ ≤ C * δ := mul_le_mul_of_nonneg_right w234689 hδ
      have b := mul_le_mul_of_nonneg_right w234689 hro
      linarith
  · intro ζ₁ hζ₁
    refine w879698 (w835452 ζ₁ hζ₁) (mul_le_mul_of_nonneg_right ?_ w494859)
    have d1 := mul_le_mul_of_nonneg_right w726338 (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 3 * Real.sqrt ε₁)
    have d2 := mul_le_mul_of_nonneg_right w726338 hro
    linarith
  · exact w132258 w238325 le_rfl (div_le_div_of_nonneg_right w221389 (by linarith))

end w920300.v599355.w148757
