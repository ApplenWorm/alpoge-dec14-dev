module
public import P.M66266
public import P.M47732
public import P.M00699
public import P.M70536
public import P.M03453
public import P.M51188
public import P.M52460
public import P.M88318
public import P.M23067
public import P.M68962
public import P.M55310
public import P.M15019
public import P.M79990
public import P.M42560

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w784141

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.v468098.w167928

open Classical

namespace w184827

theorem w656752 {P : w189047} {m : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0)
    (h : P.v364617 m 0 (w771498.w355499 η)) : P.v364617 m k₀ (w517947 η) := by
  unfold w189047.v364617 at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, fun j k w713276 => ?_⟩
  obtain ⟨h0, h1⟩ := h.2.2.2 j k w713276
  refine ⟨hk₀.trans h0, lt_of_lt_of_le h1 ?_⟩
  unfold w771498.w355499 w517947
  apply Int.ceil_mono
  apply div_le_div_of_nonneg_right _ hη.le
  exact Real.log_le_log (by norm_num) (by norm_num)

end w184827

set_option maxHeartbeats 800000 in
theorem w730213 (hH : w416668) : ∃ (w269188 C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce → ∃ c : ℕ,
    ∀ {B x w743383 Θ : ℝ} {w : w883580.w178017} {sc : w816080} {h η : ℝ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
      {w914655 : Φ × Fin (sc.n + 1) → w189047} {k₀ : ℤ} {eq eq₁ e'' : ℕ} {D R o ν w007838 U δ δ₁ : ℝ},
    1 ≤ x → w456370 ce c C₀ B x w743383 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    v037641 h η (1 / 20) sc.n k₀ → Real.exp (-(k₀ * η)) ≤ w743383 →
    v599355.w737879 w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) w914655 k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * w007838 → w007838 ≤ Θ →
    (eq : ℝ) * Real.log 2 ≤ w743383 → eq₁ ≤ eq → e'' + 3 * w021946 (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    ∃ s : v568754 w sc h η (w934859 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (fun _ => 2 ^ e'')
        ((w021946 (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (w386538 Φ (1 / 20) sc.n) * w288658 (1 / 20) sc.n * (w007838 + 1))
        (Θ ^ 40) (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η))),
      w648824.w974681 sc (w858600 h η (w934859 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η)) s.y (3 * sc.n * Real.log sc.Y)
        (U - Θ ^ 20) (δ + 2 * Real.sqrt η) := by
  obtain ⟨w833587, w075270, C₁, hC₁, hrc⟩ := w662927 hH
  obtain ⟨w929975, hA⟩ := w920300.v468098.w587950
  obtain ⟨w956120, w827350⟩ := w707852 (w075270 + w929975 + 8)
  obtain ⟨w725936, hsup⟩ := w920300.w502244.w746093 hH
  refine ⟨max w833587 (max w956120 w725936), w075270 + w929975 + 8, C₁ + 1, by linarith, ?_⟩
  intro ce hce
  obtain ⟨c₁, w138051⟩ := hrc ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, hsf'⟩ := w827350 ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨cS, w309750⟩ := hsup ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  clear hrc w827350 hsup
  refine ⟨2 * (c₁ + c₂ + cS + w929975 + ⌈C₁⌉₊ + 100), ?_⟩
  intro B x w743383 Θ w sc h η Φ _ _ _ w914655 k₀ eq eq₁ e'' D R o ν w007838 U δ δ₁ hx hS hN hX w469651 w721042 w315701 w221876 w199998 hD0
    w706330 w116903 w939206 w522544 hδ1 w189869 w375702 w221587 w557827 w592360 heq w221230 he'' w514117
  set c₀ : ℕ := c₁ + c₂ + cS + w929975 + ⌈C₁⌉₊ + 100 with hc₀
  obtain ⟨w889606, he, w112154, w908082, w726002, -, w181890, w937033, w671688, w570205⟩ :=
    hsf' hx (w456370.mono hx (by omega) le_rfl le_rfl hS)
  clear hsf'
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w889606.1
  have w735590 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w154330 : (5000 : ℝ) ≤ Real.log sc.T := w239248.w233817 w889606.1
  have w565757 : (0 : ℝ) ≤ Real.log sc.T := le_trans (by norm_num) w154330
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have w423507 : (0 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have w796717 : (100 : ℝ) ≤ w743383 := hS.w625377
  have w101576 : w743383 ≤ Θ := hS.w183412
  have hn2 : 2 ≤ sc.n := hS.step.w917391
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hY : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log w735590 (w112154.trans (w908082.trans w726002))
  have w722820 : (1 : ℝ) ≤ Real.log sc.Y := le_trans (by norm_num) (w154330.trans hY)
  have w075696 : (sc.n : ℝ) * 5000 ≤ w743383 :=
    (mul_le_mul_of_nonneg_left (w154330.trans hY) w143865).trans hS.w370372
  have w899090 : (sc.n : ℝ) ≤ Θ := le_trans (le_mul_of_one_le_right w143865 (by norm_num)) (w075696.trans w101576)
  have w420040 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ w857782) w570205
  have w133326 : (0 : ℝ) < h := lt_of_lt_of_le one_pos w420040
  have w646872 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log w735590 w112154
  have w857012 : Real.log sc.T ≤ Θ := w646872.trans (hS.hT.trans w101576)
  have w251034 : ∀ a : ℕ, a ≤ 2 * c₀ → (a : ℝ) * Real.log sc.T ≤ sc.n := fun a ha =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) w565757).trans
      ((mul_le_mul_of_nonneg_left w646872 (Nat.cast_nonneg _)).trans hS.w731378)
  have w313674 : ∀ a N : ℕ, 2 * a ≤ 2 * c₀ → sc.n ≤ N → sc.T ^ a ≤ (2 : ℝ) ^ N := fun a N ha hN' =>
    w239248.w035432 w735590 w565757 (w251034 (2 * a) ha) hN'
  have w261043 : (w021946 (1 / 20) sc.n : ℝ) + 1 ≤ w743383 := w239248.w448968 w075696 w796717
  have w076686 : (w021946 (1 / 20) sc.n : ℝ) ≤ w743383 := le_trans (le_add_of_nonneg_right zero_le_one) w261043
  have w643445 := w239248.w846975 hS.step.names (w261043.trans w101576)
  have w739633 : 1 / (1 / 20 : ℝ) ≤ w743383 := le_trans (by norm_num) w796717
  have w963039 : Θ ≤ Θ ^ 2 := le_self_pow₀ w650868 (by norm_num)
  have w155282 : 100 * Θ ≤ Θ ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hΘ w423507
  have w309779 : ∀ a : ℕ, a ≤ 2 * c₀ → Θ ^ a ≤ sc.T := fun a ha =>
    (pow_le_pow_right₀ w650868 ha).trans hS.step.pow_le
  have w245485 : Θ ^ 2 ≤ sc.T := w309779 2 (by omega)
  have w846707 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have w428898 : Θ ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (pow_le_pow_right₀ w650868 (by omega)).trans (w671688.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)))
  have htT : (sc.T ^ (1 / 1000 : ℝ)) ^ 2 ≤ sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul w735590.le]
    calc sc.T ^ ((1 / 1000 : ℝ) * ((2 : ℕ) : ℝ)) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w048194 : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 8 := by
    have h4 : (10 : ℝ) ^ 6 ≤ Θ ^ 6 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 6)
    calc 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 6 * Θ ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Θ ^ 8 := by ring
  have w061428 : 100 * Θ ≤ Θ ^ 8 := w155282.trans (le_trans (le_mul_of_one_le_left (by positivity) (by norm_num)) w048194)
  have w923935 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := w061428.trans w428898
  have w987792 : Θ ^ 8 / 16 ≤ U := le_trans (div_le_div_of_nonneg_right w428898 (by norm_num)) w721042
  have hS2 : w456370 ce c₁ w075270 B x w743383 (Θ ^ 2) sc h η (Fintype.card (w386538 Φ (1 / 20) sc.n)) := by
    have h2 : w456370 ce (c₀ * 2) (w075270 + w929975 + 8) B x w743383 Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) := by
      rw [mul_comm]; exact hS
    exact w456370.mono hx (by omega) (by omega) le_rfl (w456370.pow hx (by norm_num) w643445 h2)
  obtain ⟨u, -⟩ := w138051 (e' := e'' + 4 * sc.n) (e₂ := e'' + 2 * sc.n) hx hS2 hN w076686 w739633 hX w469651
    (le_trans (div_le_div_of_nonneg_left w846707 (by norm_num) (by norm_num)) w721042) w315701 w221876 (w199998.trans w963039) hD0
    (w706330.trans (mul_le_mul_of_nonneg_left w963039 w133326.le)) w116903
    (w939206.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))) le_rfl heq w522544 hδ1 w189869 w375702 w221587 w557827
    (w592360.trans w963039) (by omega) (by omega) (by omega)
    (w514117.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))))
  clear w138051
  have hX1 : (1 : ℝ) ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have hk : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.w721048
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨hk, hN.w890138.le⟩))
  obtain ⟨q₀, w244112, w022436, w360158⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 * Real.exp (-(k₀ * η))⌉₊
    (by positivity)
  obtain ⟨w722343, w131105⟩ := w239248.w579142 hX1 w022436 w360158
  clear w022436 w360158
  have w029736 : Real.exp (-(k₀ * η)) ≤ Θ := hX.trans w101576
  have w897802 : 8 * Θ ≤ sc.T := le_trans (le_trans (mul_le_mul_of_nonneg_right (by norm_num) w423507) w155282) w245485
  have w474728 : (q₀ : ℝ) ≤ sc.T := w131105.trans ((mul_le_mul_of_nonneg_left w029736 (by norm_num)).trans w897802)
  have w957931 : (10 : ℝ) ≤ sc.T := le_trans (by linarith) w897802
  have w028520 := w309750 (2 * c₀) (by omega) B x w sc h η sc.n k₀ (w517947 η) q₀ (3 * sc.n * Real.log sc.Y)
    (U - 3 * Θ ^ 2 + 30 * Real.log sc.T) hS.w370779 w889606 hN.w890138 (le_trans hS.step.w536597 (by norm_num))
    (hN.w721048.trans (Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.w890138.le))) w244112 w474728
    (w239248.w330158 hN.w890138 hS.step.w536597 w722343 w957931)
    (w029736.trans (w963039.trans w245485))
    (w239248.w316901 w133326 hS.w370779.w849148 (w029736.trans (w963039.trans w245485)))
    ((w239248.w027349 hN.w890138 hS.step.w536597).trans (le_trans (by norm_num) w957931))
    (w239248.w362194 hN.w890138 hS.step.eta hN.w721048 w029736 (le_trans (by norm_num) hΘ) (w309779 3 (by omega)))
    le_rfl
    (w239248.w029669 (w251034 cS (by omega)) (by exact_mod_cast hn2) w722820)
    (w239248.w166200 w315701 htT (le_trans (by linarith) w923935) (w857012.trans (le_trans (by linarith) w923935)) w423507)
  have w142431 : Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) ≤ Θ := by
    rw [w239248.w292409]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans w101576)
  have w049930 : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hS.w370372.trans w101576) (by norm_num)
  obtain ⟨w161096, w307765, hQq, w328297, w127002⟩ := w239248.w181366
    (A := ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) * sc.T ^ 10) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 3 * Θ ^ 2 - 20 * Real.log sc.T)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_two_pow) (one_le_pow₀ w857782))
    (by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
      have := w239248.w167556 (a := Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) + 10 * Real.log sc.T +
        1 + 20 * Real.log sc.T) (U := U) (Θ := Θ) (by linarith) w987792 w048194 w155282
      linarith)
    (by
      have := w239248.w167556 (a := 3 * sc.n * Real.log sc.Y + 1 + 20 * Real.log sc.T) (U := U) (Θ := Θ)
        (by linarith) w987792 w048194 w155282
      linarith)
  have : NeZero w161096 := ⟨w307765.ne'⟩
  obtain ⟨hs1, w122819, w358275⟩ := w239248.w562369 (W := Fintype.card (w386538 Φ (1 / 20) sc.n))
    (E := e'' + 4 * sc.n) w643445
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans w101576)) hΘ
  have w663229 : ((w536569 (1 / 20) sc.n).toNNReal : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal _ (le_trans (by norm_num) (w265915 hN).1)]; exact (w265915 hN).2
  have w965683 : (0 : ℝ) ≤ ((w536569 (1 / 20) sc.n).toNNReal : ℝ) := NNReal.coe_nonneg _
  have hrange := w239248.v351515 w965683 w663229 hs1 w122819 w857782 w857012 hΘ
  have w538866 : Θ ^ 13 ≤ sc.T := w309779 13 (by omega)
  have w930347 : (0 : ℝ) ≤ ∑ l, (w398373 (1 / 20) sc.n l : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have w448513 : ∑ l, (w398373 (1 / 20) sc.n l : ℝ) ≤ (w021946 (1 / 20) sc.n : ℝ) + 1 := w809944 hN
  have hρ : (w288658 (1 / 20) sc.n : ℝ) ≤ 2 * Θ := by
    unfold w288658; push_cast
    have : (2 : ℝ) * sc.n ≤ w743383 := le_trans (mul_le_mul_of_nonneg_right (by norm_num) w143865 |>.trans_eq (mul_comm _ _))
      w075696
    linarith
  have w076856 : 0 ≤ w007838 := w239248.w868854 (by exact_mod_cast Fintype.card_pos) w557827
  have w518890 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ w857782 (by omega)).trans w570205
  have w203211 : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) w735590.ne']
    have := hS.hT
    linarith
  have w080981 := w561125.w660518 (K := ⌈C₁⌉₊) w930347 (w448513.trans (w261043.trans w101576)) hD0 w706330
    (le_trans (by norm_num) hC₁) (w239248.w232615 (le_trans (by norm_num) hΘ)) (Nat.cast_nonneg _) w643445
    (Nat.cast_nonneg _) hρ w076856 w592360 hΘ (w309779 _ (by omega)) w518890 w203211
  have w240912 : (0 : ℝ) ≤ sc.T ^ 6 * Real.log (h * sc.T ^ 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
  obtain ⟨st, -, w726839⟩ := hA (m := sc.n) (k₀ := k₀) (k₁ := w517947 η) (q := fun _ => 2 ^ (e'' + 4 * sc.n))
    (q₂ := fun _ => 2 ^ (e'' + 2 * sc.n)) (q₃ := fun _ => 2 ^ (e'' + sc.n)) (q'' := fun _ => 2 ^ e'')
    (Q := fun _ => w161096) (K := w459410 (β := 1 / 20) h η w914655) (P' := w053920 (β := 1 / 20) h η k₀)
    (P := w934859 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (w219439 := Real.sqrt sc.n)
    (s := (Fintype.card (w386538 Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1)
    (w536569 (1 / 20) sc.n).toNNReal u.u w889606 (w239248.w174030 he (by omega) w857782) w028520
    (fun α => w184827.w656752 hN.w890138 hN.w721048
      (w920300.v468098.w167928.w904235 hN (fun β => w615781 hN w469651 β) α))
    (fun α => w923595 hN.h_pos hN.w890138 hN.w751549 hN.w496059 hN.w879364 hN.w721048 α)
    (fun α => w184827.w656752 hN.w890138 hN.w721048 (w437411 hN α)) w663229
    (fun α j k => w852537 hN w469651 α j k) (fun α j k => w220506 hN α j k)
    (w643445.trans ((pow_le_pow_right₀ w650868 (by norm_num)).trans w428898))
    (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n)))
    (w239248.w135447 (by exact_mod_cast (by omega : 1 ≤ sc.n))
      (w899090.trans (le_trans (le_mul_of_one_le_left w423507 (by norm_num)) w923935)))
    (fun α => (w920300.v599355.w243482.w837374 hN.h_pos hN.w890138 (le_trans hS.step.w536597 (by norm_num))
      le_rfl (w437411 hN α)).trans (Real.sq_sqrt w143865).ge)
    (w239248.w407807 w315701 w857012 (le_trans (by linarith) w923935) w423507)
    (fun _ => w239248.w167556 (by linarith) w987792 w048194 w155282)
    (w239248.w350735 (Real.log_le_log (by exact_mod_cast w244112.pos) (w474728.trans (w112154.trans (w908082.trans w726002))))
      (w251034 cS (by omega)) w722820)
    (by
      have hb : ((w929975 : ℝ) + 60) * Real.log sc.T ≤ 3 * Θ := by
        have := w251034 (w929975 + 60) (by omega)
        push_cast at this
        linarith
      exact w239248.w479782 w049930 hb w987792 w048194 w155282)
    (fun _ => w239248.w257056 (w313674 4 (2 * sc.n) (by omega) (by omega)) rfl)
    (fun _ => w239248.w257056 (w313674 4 (2 * sc.n) (by omega) (by omega)) (by omega))
    (fun _ => pow_dvd_pow 2 (by omega))
    (fun _ => w239248.w257056 (w313674 w929975 sc.n (by omega) le_rfl) (by omega))
    (fun _ => w239248.w363964 w244112.pos w131105 (w251034 cS (by omega)) w514117 (by omega))
    (fun _ => w239248.w363964 w244112.pos w131105 (w251034 cS (by omega)) w514117 le_rfl)
    (fun _ => hQq) (fun _ => ⟨w328297, w127002⟩) u.rat u.abv
    (fun X hX' => by
      have hcard : Real.log (Fintype.card (Box fun _ : w386538 Φ (1 / 20) sc.n => 2 ^ (e'' + 4 * sc.n))) ≤
          ((Fintype.card (w386538 Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1) ^ 2 := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.cast_pow, Real.log_pow,
          w239248.w292409]
        exact w358275
      have w746614 : (Θ ^ 2) ^ 6 ≤ sc.T := by rw [← pow_mul]; exact w309779 12 (by omega)
      have w121936 := w239248.w302211 w965683 w663229 hs1 w122819 w857782 w857012 hΘ
      have w775088 := w499848 w181890 (w536569 (1 / 20) sc.n).toNNReal (w663229.trans w857782) hs1 (w122819.trans (w309779 4 (by omega)))
        hcard w746614 (w121936.trans w538866) ((le_add_of_nonneg_right w240912).trans w080981) u.rat
      refine (w972324 w775088 X hX').trans ?_
      have w122121 : o ≤ 1 := w939206.trans (Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num))
      have w594750 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num)
      exact w239248.w336850 le_rfl
        (add_le_add ((mul_le_mul_of_nonneg_left w122121 (by positivity)).trans_eq (mul_one _)) w594750)
        w965683 w663229 hs1 w122819 w857782 w857012 hΘ (w309779 28 (by omega)))
    u.upper u.mod w181890 hs1 (w122819.trans (w309779 4 (by omega)))
    (by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow, w239248.w292409]
      linarith)
    (by linarith)
    (by linarith)
  have w896916 : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr (le_trans hS.step.w536597 (by norm_num))
  have hP : (160000 : ℝ) ≤ Θ ^ (w075270 + w929975 + 8) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 3)) (pow_le_pow_right₀ w650868 (by omega))
  obtain ⟨w821802, w064481, w660506, w954428⟩ := w561125.w608361 w857782 hN.w890138 (le_trans hS.step.w536597 (by norm_num)) hP w937033
  have hM1 : (1 : ℝ) ≤ Fintype.card (w386538 Φ (1 / 20) sc.n) := by exact_mod_cast Fintype.card_pos
  have w038255 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow w857782 (by norm_num)
  have w122504 : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_trans (by norm_num : (10 : ℝ) ≤ 100 * 100) (mul_le_mul_of_nonneg_left hΘ (by norm_num))) w923935
  have w415140 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ w038255 (by norm_num)) htT
  have hκ := w561125.w183099 (M := (Fintype.card (w386538 Φ (1 / 20) sc.n) : ℝ)) (S := sc.T ^ (1 / 1000 : ℝ))
    w857782 (by positivity) (w643445.trans w245485) w846707 w415140 (by positivity) w954428
  have w736210 : (0 : ℝ) ≤ ∑ α, w081091 sc.n (w858600 h η (w934859 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (w858600 h η (w934859 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) := by
    apply Finset.sum_nonneg
    intro α _
    unfold w081091
    exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
      div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hG : ∑ α, w081091 sc.n (w858600 h η (w934859 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (w858600 h η (w934859 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) ≤
        (Fintype.card (w386538 Φ (1 / 20) sc.n) : ℝ) * Real.sqrt sc.n ^ 2 := by
    calc _ ≤ ∑ _α : w386538 Φ (1 / 20) sc.n, Real.sqrt sc.n ^ 2 := Finset.sum_le_sum fun α _ =>
          (w920300.v599355.w243482.w837374 hN.h_pos hN.w890138 (le_trans hS.step.w536597 (by norm_num))
            le_rfl (w437411 hN α)).trans (Real.sq_sqrt w143865).ge
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w775035 : (1 : ℝ) ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n))
  have w132769 : Real.sqrt sc.n ≤ sc.n := w239248.w135447 (by exact_mod_cast (by omega : 1 ≤ sc.n)) le_rfl
  have w908112 : (0 : ℝ) ≤ w648824.v670591 sc 4 := by unfold w648824.v670591; positivity
  have hce : (0 : ℝ) ≤ w648824.w729643 sc := by unfold w648824.w729643 w648824.v670591; positivity
  have w336326 : (0 : ℝ) ≤ w001460 ((Fintype.card (w386538 Φ (1 / 20) sc.n) : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := by
    unfold w001460; exact Real.sqrt_nonneg _
  have hε : Real.sqrt (w167189 sc (∑ α, w081091 sc.n (w858600 h η (w934859 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
        (w858600 h η (w934859 (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)) (Fintype.card (w386538 Φ (1 / 20) sc.n))
        (Real.sqrt sc.n) (δ + Real.sqrt η + 3 * w648824.v670591 sc 4) (8 * δ₁ + Real.sqrt η + 4 * w648824.v670591 sc 4) sc.T⁻¹ 2
        (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card (w386538 Φ (1 / 20) sc.n)) ≤
      Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by linarith), mul_comm _ (Fintype.card (w386538 Φ (1 / 20) sc.n) : ℝ)]
    unfold w167189
    refine (w561125.w137634 hM1 w736210 hG w775035 (by positivity) (by positivity) hce (by positivity)
      (by positivity) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (w561125.w797205 (Real.sqrt_nonneg _) w132769 w522544 w189869 hN.w890138.le
      w821802 w064481 w660506 hκ) (by linarith)
  have w653026 : (1 : ℝ) ≤ w288658 (1 / 20) sc.n := by
    exact_mod_cast (show 1 ≤ w288658 (1 / 20) sc.n by unfold w288658; omega)
  obtain ⟨st', hst'⟩ := v568754.mono
    (w561125.w319737 w448513 hD0 (le_trans (by norm_num) hC₁) hM1 w653026 w076856 hΘ w245485 w518890 w203211)
    (hrange.trans (pow_le_pow_right₀ w650868 (by norm_num : 13 ≤ 40)))
    (w561125.w952522 w663229 w857782 w122504) hε st
  refine ⟨st', ?_⟩
  rw [hst']
  exact w004620 (w561125.w465963 w857012 hΘ) (by linarith) w726839

end w920300.v468098.w784141

end
