module

public import P.M42529
public import P.M93831
public import P.M04396
public import P.M51188
public import P.M65327
public import P.M07971
public import P.M88318
public import P.M52460
public import P.M43701
public import P.M02033

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w134335.w986176

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

set_option maxHeartbeats 800000 in
theorem w369966 (hH : w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
      [Nonempty τ] (M N e : ℕ) (P : τ → w189047) (U : ℝ),
    w046837.w362625 ce c Θ B x sc h η n m τ M N e P (fun _ => e) U →
    ∀ {D R o ε δ : ℝ}, 0 ≤ D → N * D ≤ h * sc.T → 0 ≤ R → R ≤ Θ ^ 2 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) →
      0 ≤ ε → ε ≤ 1 → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : v568754 w sc h η P (fun _ => 2 ^ e) D R o ε,
      w648824.w974681 sc (fun α => (P α).w321324 h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) δ →
    ∃ s' : v568754 w sc h η (fun p : Fin N × τ => P p.2) (fun _ => 2 ^ e) (N * D + h) (Θ ^ 5 * Real.sqrt N)
        (Real.sqrt N * o + 1 / sc.T) (ε + o₁ sc),
      s'.y = w486739 N s.y ∧
      w648824.w974681 sc (fun p : Fin N × τ => (P p.2).w321324 h η) s'.y (3 * sc.n * Real.log sc.Y)
        (U - 20 * Real.log sc.T) (δ + o₁ sc) := by
  obtain ⟨cm, w954675⟩ := w502244.w027044
  obtain ⟨w390472, w619460⟩ := w046837.w821168 0
  obtain ⟨w634582, w624951⟩ := w502244.w918270 hH
  refine ⟨max (max w390472 w634582) cm, fun ce hce => ?_⟩
  obtain ⟨w229224, w077771⟩ := w619460 ce ((le_max_left _ _).trans ((le_max_left _ _).trans hce))
  obtain ⟨cS, w470542⟩ := w624951 ce ((le_max_right _ _).trans ((le_max_left _ _).trans hce))
  have w123168 : cm ≤ ce := (le_max_right _ _).trans hce
  refine ⟨max (max w229224 cS) (1000 * (cm + 200)), fun c hc => ?_⟩
  have hcR : w229224 ≤ c := (le_max_left _ _).trans ((le_max_left _ _).trans hc)
  have w234599 : cS ≤ c := (le_max_right _ _).trans ((le_max_left _ _).trans hc)
  have w982931 : 1000 * (cm + 200) ≤ c := (le_max_right _ _).trans hc
  intro Θ B x w sc h η n m τ _ _ _ M N e P U hN D R o ε δ hD0 w393929 w221876 w199998 w116903 w939206 hε0 w316566 w522544 hU s w831980
  have hst := hN.step
  have w671154 := hN.w370779
  have w285456 : (100 : ℝ) ≤ Θ := hst.ge
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w799375 : 0 < η := hst.w910063
  have w799847 : η ≤ 1 / 10000 := hst.w536597
  have w122025 : sc.T ^ 7 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
  have hh : sc.T ^ c ≤ h := w671154.w712866
  have w221341 : sc.T ≤ sc.T ^ 7 := by
    calc sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ 7 := pow_le_pow_right₀ w857782 (by norm_num)
  have w420040 : 1 ≤ h := by linarith
  have w767044 : 0 < h := by linarith
  have w347194 : sc.T ≤ h * sc.T := by nlinarith
  have w688047 : h ≤ h * sc.T := by nlinarith
  have w306346 : 1 ≤ h * sc.T := by linarith
  have w633068 : 0 < h * sc.T := by linarith
  have w262360 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w722940 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log w404670 w347194
  have w943586 : Real.log (h * sc.T) ≤ Θ := hst.hT
  have w638520 : Real.log sc.T ≤ Θ := w722940.trans w943586
  have w593036 : h * sc.T ≤ (h * sc.T) ^ c := by
    calc h * sc.T = (h * sc.T) ^ 1 := (pow_one _).symm
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ w306346 (by omega)
  have hTY : sc.T ≤ sc.Y := by
    have h1 := w671154.w406919
    have h2 := w816080.w498222 sc
    linarith
  have w597482 : 0 < sc.Y := by linarith
  have w800207 : 2 ≤ Real.log sc.T := by
    have he : Real.exp 2 ≤ sc.T := by
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h1 := Real.exp_one_lt_d9
      have h0 := Real.exp_pos 1
      rw [e2]
      nlinarith
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) he
  have w450505 : 2 ≤ Real.log sc.Y := w800207.trans (Real.log_le_log w404670 hTY)
  have hnn : sc.n = n := hN.n_eq
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.w917391
  have w143865 : (0 : ℝ) ≤ sc.n := by linarith
  have hm : m ≤ sc.n := by
    have h1 : (m : ℝ) ≤ n := hN.w206267
    rw [hnn]; exact_mod_cast h1
  have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hm
  have w013583 : (c : ℝ) * Real.log (h * sc.T) ≤ sc.n := by rw [hnn]; exact hN.w146024
  have w338353 : (cS : ℝ) ≤ c := by exact_mod_cast w234599
  have w720733 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log (h * sc.T) :=
    mul_le_mul w338353 w722940 w262360 (Nat.cast_nonneg c)
  have w981415 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.w370372
  have w741537 : (sc.n : ℝ) * 2 ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left w450505 w143865
  have hV : Θ ^ (cm + 200) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ (cm + 200)) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul, mul_comm]
      exact (pow_le_pow_right₀ w650868 w982931).trans hst.pow_le
    have h2 := Real.rpow_le_rpow (pow_nonneg (pow_nonneg w423507 _) _) h1
      (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (pow_nonneg w423507 _) (by norm_num)] at h2
    have e : ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) := by norm_num
    rwa [e] at h2
  have hsq : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt w404670.le
  have w659897 : (10 : ℝ) ≤ Real.sqrt sc.T := by nlinarith [Real.sqrt_nonneg sc.T]
  have hTs : sc.T ^ (1 / 1000 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w097701 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 4 := by
    have h4 := mul_le_mul_of_nonneg_left w659897 (Real.sqrt_nonneg sc.T)
    linarith
  have w155282 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have w134156 : 10000 * Θ ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_left w155282 w423507
    linarith
  have w635376 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ w650868 (by norm_num)
  have w053404 : Θ ^ 3 ≤ Θ ^ (cm + 200) := pow_le_pow_right₀ w650868 (by omega)
  have w619423 : 10 * ((cm : ℝ) + 130) * Θ ≤ Θ ^ (cm + 200) := by
    have h1 : ((cm + 130 : ℕ) : ℝ) < (2 : ℝ) ^ (cm + 130) := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (cm + 130) ≤ Θ ^ (cm + 130) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h3 : Θ ^ (cm + 130) * Θ ^ 2 ≤ Θ ^ (cm + 200) := by
      rw [← pow_add]; exact pow_le_pow_right₀ w650868 (by omega)
    push_cast at h1
    have h4 : 10 * Θ ≤ Θ ^ 2 := by nlinarith
    have h5 := mul_le_mul (h1.le.trans h2) h4 (by linarith) (pow_nonneg w423507 _)
    linarith
  have w486832 : 0 ≤ (cm : ℝ) * Θ := mul_nonneg (Nat.cast_nonneg _) w423507
  have w574181 : (Fintype.card τ : ℝ) ≤ 2 * Θ := hN.card_le
  have w401600 : (Fintype.card τ : ℝ) * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right w574181 w423507
    have h2 := mul_le_mul_of_nonneg_left w285456 (sq_nonneg Θ)
    nlinarith [sq_nonneg Θ]
  have w940100 : (Fintype.card τ : ℝ) * Θ ≤ sc.T := by linarith
  have hRT : R ≤ sc.T / 2 := by linarith
  have w346551 : Θ ^ 25 ≤ (N : ℝ) := hN.w265841
  have w334085 : (1 : ℝ) ≤ Θ ^ 25 := one_le_pow₀ w650868
  have hN1 : (1 : ℝ) ≤ N := w334085.trans w346551
  have w061437 : 1 ≤ N := by exact_mod_cast hN1
  have w690640 : (N : ℝ) ≤ sc.T := hN.w880545.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 2000 : ℝ) ≤ 1 by norm_num))
  have w651696 : R ^ 2 ≤ N := by
    have h1 : R ^ 2 ≤ (Θ ^ 2) ^ 2 := pow_le_pow_left₀ w221876 w199998 2
    have h2 : (Θ ^ 2) ^ 2 ≤ Θ ^ 25 := by rw [← pow_mul]; exact pow_le_pow_right₀ w650868 (by norm_num)
    linarith
  have w798747 : (10 : ℝ) ^ 10 ≤ sc.T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) w879478 5
  have w068562 : sc.T ^ 5 ≤ sc.T ^ c := pow_le_pow_right₀ w857782 (by omega)
  have w052553 : (10 : ℝ) ^ 10 ≤ h * sc.T := by linarith
  have w801319 : N * D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_left w052553 w633068.le
    nlinarith
  have w868476 : D ≤ (h * sc.T) ^ 2 / 10 ^ 10 := (le_mul_of_one_le_left hD0 hN1).trans w801319
  have w289208 : η⁻¹ ≤ Θ := hst.eta
  have w354342 : Real.exp η ≤ 101 / 100 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos η
    have h4 : Real.exp η * (-η + 1) ≤ Real.exp η * Real.exp (-η) :=
      mul_le_mul_of_nonneg_left h1 h3.le
    linarith [mul_le_mul_of_nonneg_right w799847 h3.le]
  have w445158 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have w033601 : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have w578897 : ((w771498.w355499 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    rw [w771498.w355499]; exact Int.ceil_lt_add_one _
  have w215903 : Real.log 1.8 / η ≤ ((w771498.w355499 η : ℤ) : ℝ) := by rw [w771498.w355499]; exact Int.le_ceil _
  have w371724 : ((w771498.w355499 η : ℤ) : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right w578897 w799375
    have e : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have w306636 : (0 : ℝ) < ((w771498.w355499 η : ℤ) : ℝ) := lt_of_lt_of_le (div_pos w445158 w799375) w215903
  have w166420 : (0 : ℤ) ≤ w771498.w355499 η := by
    have : (0 : ℤ) < w771498.w355499 η := by exact_mod_cast w306636
    omega
  have w703382 : Real.exp (((w771498.w355499 η : ℤ) : ℝ) * η) ≤ 1.8 * (101 / 100) := by
    calc Real.exp (((w771498.w355499 η : ℤ) : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) :=
          Real.exp_le_exp.mpr w371724
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.8 * (101 / 100) := by linarith
  have w029414 : ((w771498.w355499 η : ℤ) : ℝ) ≤ Θ + 1 := by
    have : Real.log 1.8 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr w799375.le) (by linarith)
    linarith
  obtain ⟨w350050, -, -, rat⟩ := w077771 c hcR Θ B x w sc h η n m τ M N e P (fun _ => e) U w767044 w799375 (by linarith) hN
  have w356582 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
  have w116735 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hlo : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by
    have h1 := mul_le_mul_of_nonneg_right hn2 (by linarith : (0 : ℝ) ≤ Real.log sc.Y)
    linarith
  have w982076 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w531711 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := w982076.trans w097701
  have sup := w470542 c w234599 B x w sc h η m 0 (w771498.w355499 η) (3 * sc.n * Real.log sc.Y)
    (U - 10 * Real.log sc.T + 30 * Real.log sc.T) w671154 w350050 w799375 (by linarith) w166420
    (by simp only [Int.cast_zero, sub_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; linarith)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact w671154.w669941)
    (w703382.trans (by linarith))
    (by simp only [sub_zero]; linarith)
    hm hlo w531711
  obtain ⟨α₀⟩ := hN.nonempty
  have hE : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ (2 : ℝ) ^ e := hN.w787621 α₀
  have w138262 : 3 * (sc.n : ℝ) * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := Real.log_le_log (mul_pos (pow_pos w597482 _) (pow_pos w633068 _)) hE
    rw [Real.log_mul (pow_pos w597482 _).ne' (pow_pos w633068 _).ne'] at h1
    simp only [Real.log_pow] at h1
    push_cast at h1
    linarith
  have w390114 : (m : ℝ) * Real.log 5 ≤ sc.n * 4 :=
    (mul_le_mul_of_nonneg_right hm' w116735).trans (mul_le_mul_of_nonneg_left w356582 w143865)
  have w275866 : (m : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * sc.n * Real.log sc.Y := by linarith
  have hlq : Real.log (((2 ^ e : ℕ)) : ℝ) = e * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hle : (e : ℝ) * Real.log 2 ≤ Θ := hN.w900685
  have w208711 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U := hN.w883062
  have w681963 : sc.e ≤ (sc.T ^ cm)⁻¹ := by
    rw [w671154.w314360]; exact inv_anti₀ (pow_pos w404670 _) (pow_le_pow_right₀ w857782 w123168)
  have w254702 : w117493 s.y ≤ R + o + 1 := (w855313.w626253 w221876 w116903 s.rat).trans (by linarith)
  have hσ1 : 1 ≤ Fintype.card τ := Fintype.card_pos
  have w274091 : 3 * sc.n * Real.log sc.Y + ((cm : ℝ) + 30) * Real.log sc.T ≤ U - 10 * Real.log sc.T := by
    have h1 := mul_le_mul_of_nonneg_left w638520 (by positivity : (0 : ℝ) ≤ (cm : ℝ) + 40)
    linarith
  obtain ⟨s', w952550, hab⟩ := w954675 (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := 0)
    (k₁ := w771498.w355499 η) (lo := 3 * sc.n * Real.log sc.Y) (U := U - 10 * Real.log sc.T)
    (zc := (m : ℝ) * Real.log 5 + cS * Real.log sc.T) (z := Θ) (σ := τ) (P := P) (q := fun _ => 2 ^ e)
    (D := D) (R := R) (o := o) (ε := ε) (S := (h * sc.T) ^ 2) (S₁ := sc.T) (w480636 := 1 / sc.T) N
    (ν := R + o + 1) w350050 w681963 sup hN.w191144
    (fun _ => by show _ ≤ Real.log (((2 ^ e : ℕ)) : ℝ); rw [hlq]; linarith)
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) ≤ Θ; rw [hlq]; exact hle) w650868 w401600 rat hRT w940100 w868476
    (fun _ => by show Real.log (((2 ^ e : ℕ)) : ℝ) + _ ≤ _; rw [hlq]; linarith)
    w274091 (by linarith) w982076 w061437 w690640 w801319 w651696 (by linarith) hσ1 s w254702
  have hD' : (N : ℝ) * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ N * D + h := by
    have h1 : Real.log ((h * sc.T) ^ 2) ≤ 2 * sc.T := by
      rw [Real.log_pow]; push_cast; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg w404670.le 5)
    have h3 : sc.T ^ 5 * (2 * sc.T) ≤ sc.T ^ 7 := by
      have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ sc.T by linarith) (pow_nonneg w404670.le 6)
      linarith
    linarith
  have w122121 : o ≤ 1 := w939206.trans (Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num))
  have hk : 10 * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 := by
    have h1 : R + o + 1 + o + 1 ≤ Θ ^ 2 + 4 := by linarith
    have h2 := mul_le_mul h1 w638520 w262360 (by positivity)
    have w911673 := mul_le_mul_of_nonneg_left w155282 (pow_nonneg w423507 3)
    linarith
  have hR' : 10 * Real.sqrt N * (R + o + 1 + o + 1) * Real.log sc.T ≤ Θ ^ 5 * Real.sqrt N := by
    have := mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg (N : ℝ))
    linarith
  obtain ⟨s'', hs''⟩ := w502244.v568754.mono hD' hR' le_rfl le_rfl s'
  have hab' := hab δ w831980
  have w094317 : U - 10 * Real.log sc.T - 10 * Real.log sc.T = U - 20 * Real.log sc.T := by ring
  rw [w094317] at hab'
  refine ⟨s'', by rw [hs'', w952550], ?_⟩
  rw [hs'']
  exact hab'

end w920300.v599355.w134335.w986176
