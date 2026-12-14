module
public import P.M91130
public import P.M66799
public import P.M86618
public import P.M52190
public import P.M61984
public import P.M12749
public import P.M56437
public import P.M59387
public import P.M37165
public import P.M01033
public import P.M72078
public import P.M09247
public import P.M33598
public import P.M78781
public import P.M11212

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w652680

open w920300.Base w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.v599355

open Classical

theorem w063795 {w : w883580.w178017} {sc : w816080} {q : ℕ} [NeZero q] {ι : Type} {a b : ι → ℕ → ℝ → ℝ≥0}
    (e : a = b) {P : (ι → w889322 w (ZMod q)) → Prop}
    (h : ∀ ζ : ∀ i, w551197 w sc q (a i), (∀ i, w648824.w464626 (ζ i)) → P fun i => (ζ i).tow889322) :
    ∀ ζ : ∀ i, w551197 w sc q (b i), (∀ i, w648824.w464626 (ζ i)) → P fun i => (ζ i).tow889322 := by
  subst e; exact h

set_option maxHeartbeats 800000 in
theorem w143285 (hH : w883580.w416668) (hT : v193216.w103517) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce →
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, ∃ C₁ K c : ℕ,
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ U β : ℝ) (n κ kl w202795 w625294 R W q q₁ : ℕ) [NeZero q] [NeZero q₁],
      w437033 ce C₁ c B x sc h η ε Θ n κ kl w202795 w625294 R → 0 ≤ x → 0 < β → β ≤ 1 / 20 → η ≤ 1 / 10000 →
      (R : ℝ) ≤ w964453 h * Θ ^ (C₁ + 1) →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ w625294 →
      (w625294 : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (w737879 w sc h η β n (Fin κ) q q₁ (fun α => w891380 η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log w625294 + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-A))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * w648824.v670591 sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0) := by
  have w404670 := hT
  obtain ⟨c₀, w375616⟩ := w404670
  obtain ⟨w766643, w391041⟩ := v319926 hH
  obtain ⟨el, w361910⟩ := v388482 hH hT
  obtain ⟨ev, w035300⟩ := w415031 hH
  obtain ⟨em, w954675⟩ := v551651 hH
  obtain ⟨w485201, w851664⟩ := w361892 hH
  refine ⟨c₀ + w766643 + el + ev + em + w485201, fun ce hce => ?_⟩
  obtain ⟨_, w825489, w908345, w527224⟩ := w375616 ce (by omega)
  obtain ⟨w151962, w391041⟩ := w391041 ce (by omega) w825489 w908345
  obtain ⟨w775528, w321856, w035300⟩ := w035300 ce (by omega) w825489 w908345
  obtain ⟨w145145, cm, w954675⟩ := w954675 ce (by omega)
  obtain ⟨w230289, cr, w851664⟩ := w851664 ce (by omega)
  obtain ⟨w351293, w524708⟩ : ∃ w351293 : ℝ, w351293 = 2 * ((w151962 : ℝ) + 1) ^ 2 + 10 * ((w825489 : ℝ) + 1) + 100 := ⟨_, rfl⟩
  refine ⟨w351293, by rw [w524708]; positivity, fun A => ?_⟩
  obtain ⟨w056596, cl, w361910⟩ := w361910 ce (by omega) w825489 w908345 (A + 2)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℕ, C₁ = w825489 + w151962 + w775528 + w145145 + w230289 + w056596 + 16 := ⟨_, rfl⟩
  obtain ⟨ch, w391041⟩ := w391041 (C₁ + 1)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = C₁ + 1 + w151962 + w775528 + w145145 + w230289 + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 20000 * (K + ⌈A⌉₊ + 10) + c₀ + w908345 + w321856 + cm + cr + cl + ch := ⟨_, rfl⟩
  refine ⟨C₁, K, c, ?_⟩
  intro B x w sc h η ε Θ U β n κ kl w202795 w625294 R W q q₁ _ _ hS hx hβ hβ' hη hR hq₁ w985840 hqW w556780 w381300 hU₁ hU₂
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w735590 : 0 < sc.T := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [hS.w076532]
  have hn1 : 1 ≤ n := hS.m_pos
  have w258206 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have w316566 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hS.ε_pos).mpr (by linarith [hS.w421817])
  have w169478 : (1 : ℝ) ≤ κ := by
    rw [hS.w219194]; exact (one_le_pow₀ w316566).trans (Nat.le_ceil _)
  have w083973 : (1 : ℝ) ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le w169478 w258206
  have w236722 : sc.T ^ c ≤ h := hS.w370779.w712866
  have w706041 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ w857782
  have w420040 : (1 : ℝ) ≤ h := w706041.trans w236722
  have w306346 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w094685 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w537358 : (1 : ℝ) ≤ W := (one_le_mul_of_one_le_of_one_le w094685 w957931).trans hqW
  have w671975 : (1 : ℝ) ≤ C₁ := by exact_mod_cast (show 1 ≤ C₁ by omega)
  have w594554 : ∀ (a y : ℝ) (C' c' : ℕ), 1 ≤ a → 1 ≤ y → C' ≤ C₁ → c' ≤ c →
      a * (C' : ℝ) ^ n * ((κ : ℝ) * n) ^ C' * y ^ c' ≤ a * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * y ^ c := by
    intro a y C' c' ha hy hC hc'
    have ha0 : 0 ≤ a := by linarith
    have hy0 : 0 ≤ y := by linarith
    have h1 : (C' : ℝ) ^ n ≤ (C₁ : ℝ) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hC) n
    have h2 : ((κ : ℝ) * n) ^ C' ≤ ((κ : ℝ) * n) ^ C₁ := pow_le_pow_right₀ w083973 hC
    have h3 : y ^ c' ≤ y ^ c := pow_le_pow_right₀ hy hc'
    apply mul_le_mul _ h3 (pow_nonneg hy0 _) (mul_nonneg (mul_nonneg ha0 (by positivity)) (by positivity))
    apply mul_le_mul _ h2 (by positivity) (mul_nonneg ha0 (by positivity))
    exact mul_le_mul_of_nonneg_left h1 ha0
  have w877388 : (1 : ℝ) ≤ w625294 := le_trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le w537358 (one_le_pow₀ w671975)) (one_le_pow₀ w083973)) w706041) w556780
  have : NeZero W := ⟨by exact_mod_cast (show (W : ℝ) ≠ 0 by linarith)⟩
  have : NeZero w625294 := ⟨by exact_mod_cast (show (w625294 : ℝ) ≠ 0 by linarith)⟩
  have w432456 : ∀ k p : ℕ, 0 < k → k * p ≤ c → Θ ^ p ≤ sc.T ^ ((k : ℝ)⁻¹) :=
    fun k p hk hp => w338347.w479346 w650868 hS.w817031 hk hp
  have w850987 : ∀ p : ℕ, 1000 * p ≤ c → Θ ^ p ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro p hp
    have := w432456 1000 p (by norm_num) hp
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have w910656 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  have w611496 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w464567 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w154330 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w463900 : 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 := w338347.w072306 w735590
    ((pow_le_pow_left₀ (by norm_num) hS.w076532 10).trans (w432456 2000 10 (by norm_num) (by omega)))
  have w801486 : ∀ i, 0 ≤ w648824.v670591 sc i := fun i => by unfold w648824.v670591; exact Real.rpow_nonneg w735590.le _
  have w161585 : ∀ i j : ℕ, i ≤ j → w648824.v670591 sc i ≤ w648824.v670591 sc j := by
    intro i j hij
    unfold w648824.v670591
    apply Real.rpow_le_rpow_of_exponent_le w857782
    have : ((1 : ℝ) / 3) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    linarith
  have w423507 : 0 < Θ := by linarith
  have w671132 : w648824.v670591 sc 9 ≤ Θ ^ (-A) / 100 := by
    unfold w648824.v670591; exact w338347.w348064 w735590 hS.w076532 (w432456 19683 _ (by norm_num) (by omega))
  have hS0 := hS.mono hx (show 0 ≤ C₁ by omega) (show c₀ ≤ c by omega)
  have hST := hS.mono hx (show w825489 ≤ C₁ by omega) (show w908345 ≤ c by omega)
  have w965514 := hS.mono hx (show w151962 ≤ C₁ by omega) (show ch ≤ c by omega)
  have w285604 := hS.mono hx (show w056596 ≤ C₁ by omega) (show cl ≤ c by omega)
  have w970961 := hS.mono hx (show w775528 ≤ C₁ by omega) (show w321856 ≤ c by omega)
  have w898539 := hS.mono hx (show w145145 ≤ C₁ by omega) (show cm ≤ c by omega)
  have w612204 := hS.mono hx (show w230289 ≤ C₁ by omega) (show cr ≤ c by omega)
  have w106278 : w111917 c₀ sc hS.w623496 := by
    refine ⟨⟨?_, hS.w437426⟩, hS0.wide⟩
    rw [hS.w370779.w314360]
    exact inv_anti₀ (pow_pos w735590 _) (pow_le_pow_right₀ w857782 (by omega))
  have hϖ : ((w964453 h : ℝ≥0) : ℝ) = 2 / 5 * h := by
    unfold w964453; exact Real.coe_toNNReal _ (by linarith)
  have hRT : (R : ℝ) ≤ w964453 h * sc.T := by
    refine hR.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (pow_le_pow_right₀ w650868 (by omega)).trans hS.w817031
  obtain ⟨𝓔, w713276, hinj, w700477, w388498⟩ := w527224 w sc hS.w623496 w106278 hST.wide hST.w720465 hST.w370779.w445622 hS.w370779.w314360 hS.w350050
    ε Θ n κ hS.ε_pos hS.w421817 (by show η ≤ 1 / 10; linarith [hS.w018422]) hS.w219194 hn1 hS.w206267 hS.w937904 hS.w592938 hS.w973488
    hS.w551161 hS.w076532 hST.w589959 hST.w817031 (w964453 h) kl kl w202795 le_rfl (le_of_eq rfl)
    (by
      rw [hϖ]; simp only [w437033.w623496, w539914]
      rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
    hS.w510850 hS.w875444 w625294 hST.w265841 hS.w880545
  obtain ⟨-, w827715, w238570, -⟩ := w388498 R hST.w492416 hRT
  have w575374 := w391041 B x w sc h η ε Θ n κ kl w202795 w625294 R w965514 𝓔 ⟨w713276, hinj, w700477⟩ hR
  have w641282 : ∀ C' : ℕ, C' ≤ C₁ → (C' : ℝ) ≤ Θ := fun C' h' => le_trans (by exact_mod_cast h') hS.w589959
  have w075696 : (n : ℝ) ≤ Θ := hS.w937904
  have w263410 : (κ : ℝ) ≤ Θ := hS.w592938
  have w587115 : Real.log (w625294 : ℝ) ≤ Θ := hS.w880545
  have w343743 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg w083973
  have w248166 : 0 ≤ Real.log (w625294 : ℝ) := Real.log_nonneg w877388
  have w076415 : (w964453 h : ℝ) ≤ h := by rw [hϖ]; linarith
  have w629476 : (w151962 : ℝ) ≤ Θ := w641282 w151962 (by omega)
  obtain ⟨w966046, hX⟩ := w338347.w470399 (w151962 := w151962) hS.w076532 w629476 w075696 w263410 w083973 w877388 w587115 (by positivity) w076415
    ((pow_le_pow_right₀ w650868 (by omega)).trans hS.w817031)
  have w360823 : 0 ≤ (w151962 : ℝ) * w964453 h * n ^ 2 * (κ * (n + 1) * (Real.log w625294 + w151962 * n + w151962 * Real.log (κ * n))) + sc.T ^ ch :=
    add_nonneg w966046 (pow_nonneg w735590.le _)
  have w657332 : (5 * (n : ℝ))⁻¹ ≤ 1 / 5 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have w179270 : (0 : ℝ) ≤ (5 * (n : ℝ))⁻¹ := by positivity
  have w675665 := mul_le_mul_of_nonneg_right w657332 w360823
  have w251416 := mul_nonneg w179270 w360823
  have hTs : ∀ c' : ℕ, c' + 1 ≤ c → sc.T ^ c' * 100 ≤ h := by
    intro c' hc'
    have h1 : sc.T ^ (c' + 1) ≤ h := (pow_le_pow_right₀ w857782 hc').trans w236722
    rw [pow_succ] at h1
    have := mul_le_mul_of_nonneg_left sc.w487912 (pow_nonneg w735590.le c')
    linarith
  have w646872 : 100 * h ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_left sc.w487912 (show (0 : ℝ) ≤ h by linarith)
    linarith
  have w893703 : ∀ a : ℕ, a + 1 ≤ K → Θ ^ a * 100 ≤ Θ ^ K := by
    intro a ha
    calc Θ ^ a * 100 ≤ Θ ^ a * Θ := mul_le_mul_of_nonneg_left hS.w076532 (pow_nonneg w423507.le _)
      _ = Θ ^ (a + 1) := (pow_succ _ _).symm
      _ ≤ Θ ^ K := pow_le_pow_right₀ w650868 ha
  have w774032 : Θ ^ K ≤ sc.T ^ (1 / 1000 : ℝ) := w850987 K (by omega)
  have w301413 : 100 ≤ Θ ^ K := by have := w893703 0 (by omega); rw [pow_zero, one_mul] at this; exact this
  have w846707 : (0 : ℝ) ≤ sc.T ^ (-(49 / 50 : ℝ)) := Real.rpow_nonneg w735590.le _
  have w038255 : sc.T ^ (-(49 / 50 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
  have w155282 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := w850987 2 (by omega)
  have w134156 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := w850987 3 (by omega)
  have w859446 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hS.w076532]
  have w184674 : 5 * (100 * (n : ℝ) + 2) + 100 ≤ Θ ^ 3 := by
    have : Θ * 10000 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_left w859446 w423507.le
      have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
      linarith
    linarith
  have w418994 : 0 ≤ (w825489 : ℝ) * n ^ 3 * Real.sqrt (ε * κ) := by positivity
  have w881168 := w161585 7 9 (by norm_num)
  have w238992 := w161585 2 9 (by norm_num)
  have w577607 := w801486 7
  have w665094 := w801486 9
  have w522544 : (0 : ℝ) ≤ Θ ^ (-(A + 2)) := Real.rpow_nonneg w423507.le _
  have w513716 : (0 : ℝ) ≤ Θ ^ (C₁ + 1 + w151962) := pow_nonneg w423507.le _
  have w961853 : (0 : ℝ) ≤ Θ ^ w775528 := pow_nonneg w423507.le _
  have hm0 : (0 : ℝ) ≤ Θ ^ w145145 := pow_nonneg w423507.le _
  have hr0 : (0 : ℝ) ≤ Θ ^ w230289 := pow_nonneg w423507.le _
  have w251317 : (0 : ℝ) ≤ sc.T ^ w321856 := pow_nonneg w735590.le _
  have w758459 : (0 : ℝ) ≤ sc.T ^ cm := pow_nonneg w735590.le _
  have w982938 : (0 : ℝ) ≤ sc.T ^ cr := pow_nonneg w735590.le _
  have w933533 := hTs w321856 (by omega)
  have hTm := hTs cm (by omega)
  have w351038 := hTs cr (by omega)
  have w112154 := hTs ch (by omega)
  have w090268 : (0 : ℝ) ≤ w775528 * Θ ^ (-(A + 2)) := mul_nonneg (Nat.cast_nonneg _) w522544
  have w666257 := w893703 (C₁ + 1 + w151962) (by omega)
  have w807626 := w893703 w775528 (by omega)
  have w907243 := w893703 w145145 (by omega)
  have w599816 := w893703 w230289 (by omega)
  have w206498 : Real.log 𝓔.card + (Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * Real.log w625294
      ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine (w806103.w328533 𝓔 w713276 hinj (by positivity) w700477).trans ?_
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have w031201 : ((w825489 + 1 : ℕ) : ℝ) ≤ Θ := w641282 (w825489 + 1) (by omega)
    push_cast at w031201
    exact w338347.w678047 hS.w076532 w031201 w075696 w263410 w258206 w169478 w877388 w587115 (w850987 6 (by omega))
  obtain ⟨w736732, w665068, w164772, w574582⟩ := w035300 B x w sc h η ε Θ n κ kl w202795 w625294 R w970961 𝓔 ⟨w713276, hinj, w700477⟩
    (U + 30 * Real.log sc.T) (Θ ^ (-(A + 2))) _ (sc.T ^ (1 / 1000 : ℝ)) _ _ _ _ _
    (le_trans (w594554 _ _ _ _ w877388 w306346 (by omega) (by omega)) w381300)
    (by linarith [w910656]) (by linarith) le_rfl w206498 (by positivity) (by linarith)
    w360823 (by linarith) (one_le_pow₀ w650868) (by linarith) w522544 (by linarith) w577607 w846707
    (by
      intro Q _ hQ w146387 w376242 w853793 J
      obtain ⟨k, rfl⟩ := hQ
      have w053627 : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by push_cast; exact Real.log_pow 2 k
      refine w361910 B x w sc h η ε Θ n κ kl w202795 w625294 R w285604 𝓔 ⟨w713276, hinj, w700477⟩ k ?_ (by rw [← w053627]; exact w376242)
        (by rw [← w053627]; linarith) J
      have h3 : Real.exp (3 * sc.n * Real.log sc.Y) ≤ (2 : ℝ) ^ k := by
        rw [← Real.exp_log (show (0 : ℝ) < 2 ^ k by positivity), Real.log_pow]
        exact Real.exp_le_exp.mpr (by rw [← w053627]; exact w376242)
      exact le_trans (le_trans (w594554 _ _ _ _ w877388 w306346 (by omega) (by omega)) w381300) h3)
    w238570 (w315015 w827715 (by positivity) (w850987 w825489 (by omega))) w575374
  have w063513 : (q₁ : ℝ) ≤ W := by
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q₁ by positivity) w957931
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q by positivity) w957931
    linarith
  have w200516 : ∀ (a : ℝ) (c' : ℕ), 0 ≤ a → a ≤ C₁ → c' ≤ c → (a / ε) ^ n * sc.T ^ c' ≤ q₁ := by
    intro a c' ha w943180 hc'
    refine le_trans ?_ hq₁
    apply mul_le_mul _ (pow_le_pow_right₀ w857782 hc') (pow_nonneg w735590.le _) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hS.ε_pos.le) _)
    exact pow_le_pow_left₀ (div_nonneg ha hS.ε_pos.le) (div_le_div_of_nonneg_right w943180 hS.ε_pos.le) n
  have w419573 : (W : ℝ) * (w825489 : ℝ) ^ n * ((κ : ℝ) * n) ^ w825489 * sc.T ^ w908345 ≤ w625294 :=
    le_trans (w594554 _ _ _ _ w537358 w857782 (by omega) (by omega)) w556780
  have w734784 : ((w825489 : ℝ) / ε) ^ n * sc.T ^ w908345 ≤ W :=
    (w200516 _ _ (Nat.cast_nonneg _) (by exact_mod_cast (show w825489 ≤ C₁ by omega)) (by omega)).trans w063513
  have w714932 := w063795 (q := W) (funext fun α => w474271 w970961.hh w970961.hη w970961.w018422 kl w202795 α)
    (P := fun f => Le w961946 (w257361 (w := w) 𝓔 w625294 (w964453 h) R) (w889322.v361912 f)
      ((w825489 : ℝ) * n ^ 3 * Real.sqrt (ε * κ) + w648824.v670591 sc 7 + w648824.v670591 sc 9))
    (w665068 W w419573 w734784)
  have w102172 : (W : ℝ) * sc.T ^ 10 ≤ w625294 := by
    refine le_trans ?_ w556780
    have a1 : (1 : ℝ) ≤ (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w671975) (one_le_pow₀ w083973)
    have a3 : sc.T ^ 10 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
    calc (W : ℝ) * sc.T ^ 10 ≤ (W * ((C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁)) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (by linarith) a1) a3 (by positivity) (by positivity)
      _ = _ := by ring
  have w306891 : (16 : ℝ) ≤ C₁ := by exact_mod_cast (show 16 ≤ C₁ by omega)
  obtain ⟨w355150, w912079, w825293, w285731⟩ := w954675 B x w sc h η ε Θ n κ kl w202795 w625294 R w898539 W
    w102172 ((w200516 16 cm (by norm_num) w306891 (by omega)).trans w063513) (w257361 (w := w) 𝓔 w625294 (w964453 h) R) _ _ _ _ _ _ _ _ _
    (by linarith [one_le_pow₀ (n := C₁ + 1 + w151962) w650868]) (by linarith)
    (add_nonneg (mul_nonneg w179270 w360823) w251317) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by positivity) (by linarith) le_rfl (by linarith) (by linarith) w574582 w164772 w736732 w714932
  obtain ⟨I, -⟩ := w851664 B x w sc h η ε Θ n κ kl w202795 w625294 R w612204 β hβ' W q q₁ w102172 hqW w985840
    (w200516 16 cr (by norm_num) w306891 (by omega))
    (w724300 W (w257361 (w := w) 𝓔 w625294 (w964453 h) R)) _ _ _ _ _ _ _ _
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by positivity) (by linarith) (by linarith) (by linarith) w355150 w912079 w825293 w285731
  have hk₀ : (⌊Real.log ε / η⌋ : ℤ) = -(kl : ℤ) := by
    have ha : 0 ≤ Real.log ε⁻¹ / η := div_nonneg (Real.log_nonneg w316566) hS.hη.le
    rw [hS.w875444, show Real.log ε / η = -(Real.log ε⁻¹ / η) by rw [Real.log_inv]; ring, Int.floor_neg]
    congr 1
    exact (Int.natCast_ceil_eq_ceil ha).symm
  rw [hk₀]
  have w578261 : 100 ≤ w351293 := by
    rw [w524708]; linarith [sq_nonneg ((w151962 : ℝ) + 1), (Nat.cast_nonneg w825489 : (0 : ℝ) ≤ w825489)]
  have w403880 : 5 * ((w825489 : ℝ) * n ^ 3 * Real.sqrt (ε * κ)) ≤ w351293 * n ^ 3 * Real.sqrt (ε * κ) := by
    have h1 : 5 * (w825489 : ℝ) ≤ w351293 := by
      rw [w524708]; linarith [sq_nonneg ((w151962 : ℝ) + 1), (Nat.cast_nonneg w825489 : (0 : ℝ) ≤ w825489)]
    have h2 : (0 : ℝ) ≤ n ^ 3 * Real.sqrt (ε * κ) := by positivity
    linarith [mul_le_mul_of_nonneg_right h1 h2]
  have h32 : 32 * w648824.v670591 sc 9 ≤ w351293 * w648824.v670591 sc 9 := mul_le_mul_of_nonneg_right (by linarith) w665094
  have hA2 : (w775528 : ℝ) * Θ ^ (-(A + 2)) ≤ Θ ^ (-A) / 100 := w338347.w366656 hS.w076532 (w641282 w775528 (by omega))
  have w362178 : (0 : ℝ) ≤ Θ ^ (-A) := Real.rpow_nonneg w423507.le _
  refine ⟨(w737879.mono I ?_ ?_ ?_ ?_ le_rfl ?_ ?_ ?_ le_rfl le_rfl).choose⟩
  ·
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have w493008 : (w151962 : ℝ) * (w151962 + 1) + 1 ≤ w351293 := by
      rw [w524708]; nlinarith only [Nat.cast_nonneg (α := ℝ) w151962, Nat.cast_nonneg (α := ℝ) w825489]
    exact w338347.w783140 w258206 w169478 w877388 w420040 w076415 (pow_nonneg w735590.le _) w112154 w251317 w933533 w758459 hTm w982938 w351038 w493008
  ·
    linarith
  ·
    linarith [mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ w351293 by linarith) w846707]
  ·
    have hsq : Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * (n * (Real.log ε⁻¹ + 2)))
        = Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * n * (Real.log ε⁻¹ + 2)) := by rw [mul_assoc]
    linarith
  ·
    linarith
  ·
    linarith
  ·
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    linarith

end w920300.Base.w652680
