module
public import P.M91130
public import P.M72078
public import P.M09247
public import P.M23067
public import P.M00916
public import P.M33598
public import P.M37621
public import P.M19419
public import P.M05341
public import P.M27595
public import P.M52460
public import P.M32286

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w919776.w206696

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter w920300.Base

theorem w763380 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (w029106 : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : w189047.v364617 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, w579418, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [w579418 j k hj, w029106], fun j k w713276 => hsupp j k ?_⟩
  intro h0
  apply w713276
  simp only [h0, w029106]

theorem w522474 (P : w189047) (f : ℝ≥0 → ℝ≥0) (w029106 : f 0 = 0) (h η : ℝ) :
    w189047.w321324 (fun j k => f (P j k)) h η = fun j μ => f (P.w321324 h η j μ) := by
  funext j μ
  unfold w189047.w321324
  split_ifs <;> simp [w029106]

theorem w326388 {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have w122504 : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have w463900 : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) w122504)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right w122504 ht
  linarith

theorem w566736 {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem w397223 {sc : w816080} (w857782 : 1 ≤ sc.T) (hS : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    10 * w648824.v670591 sc 4 + 11 * w648824.v670591 sc 1 ≤ w648824.v670591 sc 9 := by
  have w404670 : 0 < sc.T := by linarith
  have w033666 : w648824.v670591 sc 4 = w648824.v670591 sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ := by
    unfold w648824.v670591
    rw [← Real.rpow_neg w404670.le, ← Real.rpow_add w404670]
    norm_num
  have w428469 : w648824.v670591 sc 1 ≤ w648824.v670591 sc 4 := by
    unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hE : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (242 / 19683 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hpos : 0 < sc.T ^ (242 / 19683 : ℝ) := Real.rpow_pos_of_pos w404670 _
  have hinv : 21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have w004267 : 0 ≤ w648824.v670591 sc 9 := by
    unfold w648824.v670591
    exact Real.rpow_nonneg w404670.le _
  have h21 : 21 * w648824.v670591 sc 4 ≤ w648824.v670591 sc 9 := by
    rw [w033666]
    calc 21 * (w648824.v670591 sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹)
        = w648824.v670591 sc 9 * (21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹) := by ring
      _ ≤ w648824.v670591 sc 9 * 1 := mul_le_mul_of_nonneg_left hinv w004267
      _ = w648824.v670591 sc 9 := mul_one _
  linarith

theorem w113513 (r i j : ℕ) (k : ℤ) : v407895 r i j k ≤ 1 := by
  unfold v407895
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem w562503 (η : ℝ) (m i j : ℕ) (k : ℤ) : w891380 η m i j k ≤ 1 := by
  unfold w891380
  split_ifs
  · exact w113513 _ _ _ _
  · exact zero_le_one

theorem w338795 {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 / 5 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem w726696 {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  have := z.2
  linarith

theorem w769536 {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    (w240087 η m i).v364617 m 0 (w771498.w355499 η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · simp only [w240087, w891380]
    split_ifs
    · unfold v407895
      gcongr
    · exact le_rfl
  · simp only [w240087]
    exact w726696 (w562503 η m i j k)
  · simp only [w240087, w891380]
    split_ifs
    · unfold v407895
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have h1 : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by
        rw [le_div_iff₀ hm0]
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      simp [Real.toNNReal_eq_zero.2 (by linarith : (1 : ℝ) - ((i : ℝ) + j) / m ≤ 0)]
    · simp
  · have hb : w864605 η k := by
      by_contra hk
      apply w713276
      simp [w240087, w891380, hk]
    obtain ⟨h1, h2⟩ := hb
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 hk))
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hk' hη.le)
      linarith
    · have hl : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := (Real.le_log_iff_exp_le (by norm_num)).2 h2
      have w667311 : Real.log (8 / 5) < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      have hlt : (k : ℝ) + 1 < Real.log 1.8 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have : k + 1 < w771498.w355499 η := by
        unfold w771498.w355499
        exact Int.lt_ceil.2 (by push_cast; exact hlt)
      omega

theorem w299132 {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) : (w240087 η m i).w321324 h η j μ ≤ 1 := by
  unfold w189047.w321324
  split_ifs
  · exact w726696 (w562503 η m i j _)
  · exact zero_le_one

theorem w428894 {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) :
    (w240087 η m i).w321324 h η j μ ≤ 1 / 5 := by
  unfold w189047.w321324
  split_ifs
  · exact w338795 (w562503 η m i j _)
  · exact zero_le

theorem w422316 {η : ℝ} (h : ℝ) (m i : ℕ) :
    (w891380 η m i).w321324 h η = (5 : ℝ≥0) • (w240087 η m i).w321324 h η := by
  funext j μ
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold w189047.w321324
  split_ifs
  · simp only [w240087]
    field_simp
  · simp

end w920300.Base.w919776.w206696

namespace w920300.Base.w919776

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.v599355 w920300.Filter w920300.Base

set_option maxHeartbeats 800000 in
open w206696 in
theorem w967390 (hH : w883580.w416668) : ∃ w269188 : ℕ, ∀ ce : ℕ, w269188 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : w883580.w178017) (sc : w816080) (h η ε Θ : ℝ) (m κ kl w202795 N R : ℕ) [NeZero N],
    w437033 ce C c B x sc h η ε Θ m κ kl w202795 N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : w889322 w (w502244.Box fun _ : w536022 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      v542217 y R' D o → v974137 y S Λ e →
      w974681 sc (fun α : w536022 κ m => (w240087 η m α.2).w321324 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : w536022 κ m, w551197 w sc W ((w144721 kl w202795 m α.2).w321324 h η), (∀ α, w464626 (ζ α)) →
        Le w961946 y (w889322.v361912 fun α => (ζ α).tow889322) e₁) →
      w974681 sc (fun α : w536022 κ m => (w891380 η m α.2).w321324 h η) (w889322.smul 5 (w792382 (1 / 5) (fun _ : w536022 κ m => W) y)) (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (5 * δ + v670591 sc 9) := by
  obtain ⟨w591178, hC⟩ := w920300.v599355.w594127.w206696.w907208 hH
  refine ⟨w591178, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hC ce hce
  refine ⟨0, c₁ + 10000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl w202795 N R _ H W _ w556780 w845381 y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ _ _ _ w721042 w315701
    _ _ w726839 _
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w262360 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have hΘ : (100 : ℝ) ≤ Θ := H.w076532
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w731313 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ w650868 (by omega)) H.w817031
  have w210513 : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) w731313 (by positivity)
  have w264161 : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have w702144 := w326388 w264161
  have w154330 : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow w404670]; ring
  have w134156 : Θ ^ 3 ≤ Θ ^ 10 := pow_le_pow_right₀ w650868 (by norm_num)
  have w295381 : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ w650868 (by norm_num))
  have w536155 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right w295381 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have w889606 : w648824.w841544 sc := H.w350050
  have hcard : (Fintype.card (w536022 κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [w536022, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.w937904
    have hκ : (κ : ℝ) ≤ Θ := H.w592938
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hσ : (Fintype.card (w536022 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : Θ * (2 * Θ) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have w965683 : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) w879478
    have e : ((1 / 5 : ℝ≥0) : ℝ) = 1 / 5 := by push_cast; ring
    rw [e]; linarith
  have hη : 0 < η := H.hη
  have w018422 : η ≤ 1 / 50 := H.w018422
  have w704184 : η⁻¹ ≤ sc.T - 1 := by linarith [H.w047749]
  have hmn : m ≤ sc.n := H.w206267
  have hm1 : 1 ≤ m := H.m_pos
  have w191703 : ∀ α : w536022 κ m, (w240087 η m α.2).v364617 m 0 (w771498.w355499 η) := fun α => w769536 hη hm1 _
  have hp : ∀ (α : w536022 κ m) j μ, (w240087 η m α.2).w321324 h η j μ ≤ 1 := fun α j μ =>
    w299132 h m α.2 j μ
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have w547309 : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have w419573 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right w547309.le (one_le_pow₀ w857782)) w556780
  have hq4 : (W : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) (Nat.cast_nonneg _)) w556780
  have w587115 : Real.log N ≤ Θ := H.w880545
  have w908310 : Real.log N + 30 * Real.log sc.T ≤ U := by linarith
  have w726002 : sc.lo ≤ sc.Y := by
    obtain ⟨w682678, w895930⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.w654244]; norm_num)
    exact ((sc.w694196 w682678 w895930).1).trans (sc.w694196 w682678 w895930).2
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) H.w370779.w712866
  have w306346 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have w593036 : (h * sc.T) ^ c ≤ sc.Y := le_trans H.w370779.w406919 w726002
  have w722820 : 1 ≤ sc.Y := le_trans (one_le_pow₀ w306346) w593036
  have w597482 : 0 < sc.Y := by linarith
  have w108215 : 0 ≤ Real.log sc.Y := Real.log_nonneg w722820
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
  have w619423 : ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q := by
    intro Q _ hQ
    have w307765 : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
    have hpos : 0 < sc.Y ^ sc.n * (h * sc.T) ^ c := by positivity
    rw [← Real.log_le_log_iff hpos w307765, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hc' : Real.log ((h * sc.T) ^ c) ≤ Real.log sc.Y := Real.log_le_log (by positivity) w593036
    nlinarith [mul_nonneg (sub_nonneg.2 hn1) w108215]
  have w947001 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (gg : ℕ → ℝ → ℝ≥0) (α : w536022 κ m),
      (∀ j μ, gg j μ = f ((w240087 η m α.2).w321324 h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q → Real.log Q ≤ sc.T →
      Nonempty (w.w514595 sc Q gg) := by
    intro f hf w029106 hf1 gg α hg Q _ hQ w497336
    have w112245 : gg = fun j μ => f ((w240087 η m α.2).w321324 h η j μ) :=
      funext fun j => funext fun μ => hg j μ
    subst w112245
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (w240087 η m α.2 j k))
      H.w370779 hη w018422 w704184 hmn (w763380 (w191703 α) f hf w029106 hf1)).1 Q (w619423 Q hQ) w497336
    rwa [w522474 _ _ w029106] at key
  have hex : ∀ (Q : w536022 κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) ((w240087 η m α.2).w321324 h η)) ∧
        Nonempty (w.w514595 sc (Q α) (fun j μ => min ((w240087 η m α.2).w321324 h η j μ) (1 / 5))) ∧
        Nonempty (w.w514595 sc (Q α) (fun j μ => (w240087 η m α.2).w321324 h η j μ - 1 / 5)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (w240087 η m α.2).w321324 h η)) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • ((w240087 η m α.2).w321324 h η +
          fun j μ => min ((w240087 η m α.2).w321324 h η j μ) (1 / 5)))) ∧
        Nonempty (w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • ((w240087 η m α.2).w321324 h η +
          fun j μ => (w240087 η m α.2).w321324 h η j μ - 1 / 5))) := by
    intro Q _ _ w497336 α
    have w312784 := (w497336 α).1
    have w561815 : Real.log (Q α) ≤ sc.T := by linarith [(w497336 α).2]
    refine ⟨w947001 (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => min z (1 / 5)) (fun _ _ w808970 => min_le_min_right _ w808970) (min_eq_left (by positivity))
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => z - 1 / 5) (fun _ _ w808970 => tsub_le_tsub_right w808970 _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ w808970 => by dsimp only; gcongr) (mul_zero _)
        (fun z hz => w566736 (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 5)))
        (fun _ _ w808970 => by dsimp only; gcongr) (by simp)
        (fun z hz => w566736 ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) w312784 w561815,
      w947001 (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 5)))
        (fun _ _ w808970 => by dsimp only; gcongr) (by simp)
        (fun z hz => w566736 ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) w312784 w561815⟩
  have hcell : ∀ α : w536022 κ m, ∃ ζ : w551197 w sc W
      (fun j μ => (w240087 η m α.2).w321324 h η j μ - 1 / 5), w648824.w464626 ζ := by
    intro α
    have hε0 : 0 < ε := H.ε_pos
    have h5 : (5 : ℝ) ≤ 16 / ε := by
      rw [le_div_iff₀ hε0]; linarith [H.w421817]
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => w240087 η m α.2 j k - 1 / 5)
      H.w370779 hη w018422 w704184 hmn (w763380 (w191703 α) (fun z => z - 1 / 5) (fun _ _ w808970 => tsub_le_tsub_right w808970 _)
        (zero_tsub _) (fun z hz => tsub_le_self.trans hz))).2 W ?_ ?_
    · rwa [w522474 _ (fun z => z - 1 / 5) (zero_tsub _)] at key
    · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h5 m) (by positivity)) w845381
    · have := Real.log_le_log w547309 w419573
      linarith
  have w593734 := w648824.w987399 (p := fun α : w536022 κ m => (w240087 η m α.2).w321324 h η)
    (θ := (1 / 5 : ℝ≥0)) (q' := fun _ : w536022 κ m => W)
    w889606 hσ hU' hθ w965683 hp (fun _ => hq4) (fun _ => w908310) y hex hcell w726839
  have w716434 : w974681 sc (fun α : w536022 κ m => (w240087 η m α.2).w321324 h η)
      (w792382 (1 / 5) (fun _ : w536022 κ m => W) y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (δ + v670591 sc 4) := by
    convert w593734 using 2 with α
    funext j μ
    exact (inf_of_le_left (w428894 h m _ _ _)).symm
  have w883629 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have w058347 : ∀ (Q : w536022 κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧
        Real.log (Q α) ≤ U - 10 * Real.log sc.T + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.w514595 sc (Q α) ((w240087 η m α.2).w321324 h η)) := by
    intro Q _ _ w497336 α
    exact w947001 (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α)
      (w497336 α).1 (by linarith [(w497336 α).2])
  have w362322 := w648824.w946291 (q := fun _ : w536022 κ m => N) (y := w792382 (1 / 5) (fun _ : w536022 κ m => W) y)
    (p := fun α : w536022 κ m => (w240087 η m α.2).w321324 h η) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 10 * Real.log sc.T) (δ := δ + v670591 sc 4) w889606 hσ w883629 5
  have w058641 := w362322 w058347
  have w572701 := w058641 w716434
  have w990265 : (fun α : w536022 κ m => (w891380 η m α.2).w321324 h η) =
      fun α => (5 : ℝ≥0) • (w240087 η m α.2).w321324 h η := by
    funext α
    exact w422316 h m α.2
  rw [w990265]
  refine w502244.w004620 le_rfl ?_ w572701
  have hb := w397223 w857782 (by linarith : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
  have h4 : 0 ≤ w648824.v670591 sc 4 := by unfold w648824.v670591; exact Real.rpow_nonneg w404670.le _
  have h1 : 0 ≤ w648824.v670591 sc 1 := by unfold w648824.v670591; exact Real.rpow_nonneg w404670.le _
  have w574061 : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
  rw [w574061]
  linarith

end w920300.Base.w919776
