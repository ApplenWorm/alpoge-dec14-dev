module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M86618
public import P.M97304
import P.M66979
import P.M51900
import P.M43701
import P.M45275
import P.M23067

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w952985

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.Filter w920300.v193216 w920300.w047857

open Classical

namespace w325807

theorem v351515 {w364621 w279498 w802353 ϖ w007812 t : ℝ} (w351557 : w364621 ≤ 4) (w924505 : 0 ≤ w279498) (w423963 : 0 ≤ w802353) (hϖ : 1 ≤ ϖ) (ht : t ≤ 1)
    (hc : ϖ * (4 * w279498 + 4 * w802353 + 2) + 4 ≤ w007812) : w364621 * w279498 + t ≤ w007812 / ϖ := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : w364621 * w279498 ≤ 4 * w279498 := mul_le_mul_of_nonneg_right w351557 w924505
  have h2 : w364621 * w279498 + t ≤ 4 * w279498 + 4 * w802353 + 2 := by linarith
  have h3 : (w364621 * w279498 + t) * ϖ ≤ (4 * w279498 + 4 * w802353 + 2) * ϖ := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

theorem w595755 {w364621 o r T : ℝ} (w351557 : w364621 ≤ 4) (ho : 0 ≤ o) (hr : 1 ≤ r) (hT : 1 ≤ T)
    (w287887 : 17 * (r + 1) ^ 2 ≤ T ^ (1 / 10 : ℝ)) :
    w364621 * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) + T⁻¹ ≤ 1000 * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
  have w404670 : 0 < T := by linarith
  have ha : 0 < T⁻¹ := inv_pos.2 w404670
  have e : T ^ (-(9 / 10 : ℝ)) = T ^ (1 / 10 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add w404670]
    norm_num
  have hX : 0 ≤ (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := by positivity
  have h1 : w364621 * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) ≤
      4 * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) := mul_le_mul_of_nonneg_right w351557 hX
  have h2 : 4 * (r + 1) ^ 2 * o ≤ 1000 * r ^ 2 * o :=
    mul_le_mul_of_nonneg_right (by nlinarith) ho
  have h3 : (4 * (r + 1) ^ 2 + 4 * (2 * r + r + 3) + 1) * T⁻¹ ≤ 17 * (r + 1) ^ 2 * T⁻¹ :=
    mul_le_mul_of_nonneg_right (by nlinarith) ha.le
  have h4 : 17 * (r + 1) ^ 2 * T⁻¹ ≤ T ^ (1 / 10 : ℝ) * T⁻¹ := mul_le_mul_of_nonneg_right w287887 ha.le
  rw [e]
  nlinarith [h1, h2, h3, h4]

end w325807

theorem w402183 : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (w007812 : ℕ) (D R o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → v274379 c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → w211475 η m g → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ w007812 →
    (w007812 : ℝ) ≤ 2 / 5 * h * Θ ^ C → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o →
    o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → U ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ S : w908784 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ, ∀ v : v617641,
      w790130 (w889322.smul (w364621 v) (v173046.v493246 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (w255945 r S.st.y)))
        (w007812 / (2 / 5 * h)) (C₀ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨1000, by norm_num, fun C hC ce => ⟨10000 * (⌈1000 * (C / 1000)⌉₊ + 1), fun c hc => ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ w007812 D R o ε U δ w978939 w878374 hr1 hrm hmn w531083 hq hlq w569335 w424376
    hD0 hD1 hR1 w713276 w116903 w122121 hδ hU S v
  have w155199 : 1 ≤ C / 1000 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have w654100 : 1000 * (C / 1000) = C := by ring
  have w650868 : (1 : ℝ) ≤ Θ := by linarith [w878374.ge]
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w671688 : Θ ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.T :=
    (pow_le_pow_right₀ w650868 hc).trans w878374.pow_le
  have w112154 : sc.T ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ h :=
    (pow_le_pow_right₀ w857782 hc).trans w978939.w712866
  have w420040 : 1 ≤ h := le_trans (one_le_pow₀ w857782) w978939.w712866
  have w306346 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le w420040 w857782
  have hΛ : (h * sc.T) ^ (10000 * (⌈1000 * (C / 1000)⌉₊ + 1)) ≤ sc.ω.Λ :=
    (pow_le_pow_right₀ w306346 hc).trans w978939.w659948
  have w645331 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast Fintype.card_pos
  have hrM : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; nlinarith
  have w679150 : sc.T ^ 10 ≤ (q : ℝ) := by
    refine le_trans ?_ hq
    have h1 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
    have h2 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ r + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    calc sc.T ^ 10 = 1 * 1 * 1 * sc.T ^ 10 := by ring
      _ ≤ (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by gcongr
  have w831488 : 1 ≤ Real.log q := by
    have w902941 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith [sc.w487912]) (by norm_num)
    have hq3 : Real.exp 1 ≤ (q : ℝ) := by linarith [Real.exp_one_lt_d9, sc.w487912]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log q := Real.log_le_log (Real.exp_pos 1) hq3
  have w221587 : 0 ≤ w117493 S.st.y := by
    unfold w117493; split_ifs
    exacts [dist_nonneg, le_rfl]
  have w563615 := w855313.w626253 (by linarith) w116903 S.st.rat
  have hch : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
    have h1 : (((r + 1).choose 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) :=
      Nat.choose_le_pow_div 2 (r + 1)
    have h2 : ((r + 1 : ℕ) : ℝ) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_self (by positivity) (by norm_num [Nat.factorial])
    push_cast at h1 h2
    linarith
  have N := w800853.w483221 (C / 1000) sc.T h Θ sc.ω.Λ r (Fintype.card (σ₀ × Fin (r + 1))) (Real.log q) R D o w007812
    (w117493 S.st.y) (((r + 1).choose 2 : ℕ) : ℝ) w155199 sc.w487912 w878374.ge w671688 w112154 hΛ w878374.hT
    (by exact_mod_cast hr1) hrM w878374.names w831488 hlq (by rw [w654100]; exact w569335) (by rw [w654100]; exact w424376)
    hD0 hD1 hR1 w116903 w122121 w221587 w563615 (by positivity) hch
  dsimp only at N
  obtain ⟨⟨w767044, w088852, w102513, hTS, w795835, hδ1, hδ2, hwit⟩, ⟨w447218, w669210⟩, ⟨w645603, hσ1, w940100, w242735, heR, w378356⟩,
      ⟨w783453, w261063, w671969, w331640, hc1, -, -⟩, -, -, ⟨-, w351207, -, -⟩⟩ := N
  have w080981 : w142918 ((h * sc.T) ^ 3) sc.T sc.T⁻¹ := ⟨w088852, w102513, hTS, w795835, hδ1, hδ2, ⟨sc.ω, hwit⟩⟩
  have hrows := w977064.w732206 w080981 hr1 (y := S.st.y) (by linarith) hD0 w116903 w447218 w669210 S.st.rat
  have w837062 : Real.log (∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) ≤
      (Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; exact w242735
  have w023342 := w920300.v173046.w080899 (q := fun _ : σ₀ × Fin (r + 1) => q) (q' := fun _ : σ₀ × Fin (r + 1) => q')
    w080981 v 0 (by rw [NNReal.coe_zero, add_zero]; exact w645603) hσ1 w940100 w837062
    (by rw [NNReal.coe_zero, add_zero]; exact heR) w378356 hrows
  simp only [NNReal.coe_zero, add_zero] at w023342
  have w351557 : ((w920300.Filter.w364621 v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> simp [w920300.Filter.w364621] <;> norm_num
  have w387345 := w949402 w080981 (w920300.Filter.w364621 v) (by linarith) heR w378356 w023342
  have w221341 : (17 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
    have w524411 : 1000 ≤ c := by
      have : 10000 ≤ 10000 * (⌈1000 * (C / 1000)⌉₊ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    calc (17 : ℝ) ^ (1000 : ℕ) ≤ 100 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ Θ ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) w878374.ge _
      _ ≤ Θ ^ c := pow_le_pow_right₀ w650868 w524411
      _ ≤ sc.T := w878374.pow_le
  have w299581 : (17 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    calc (17 : ℝ) = ((17 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) w221341 (by norm_num)
  have w646646 : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
  have hr' : (r : ℝ) + 1 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hrM.trans ((le_mul_of_one_le_right w646646 w831488).trans w351207)
  have hp : sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) ≤ sc.T ^ (1 / 10 : ℝ) := by
    have w404670 : 0 < sc.T := lt_of_lt_of_le one_pos w857782
    rw [← Real.rpow_add w404670, ← Real.rpow_add w404670]
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w287887 : 17 * ((r : ℝ) + 1) ^ 2 ≤ sc.T ^ (1 / 10 : ℝ) := by
    have hr0 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    calc 17 * ((r : ℝ) + 1) ^ 2 = 17 * (((r : ℝ) + 1) * ((r : ℝ) + 1)) := by ring
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ)) := by gcongr
      _ ≤ _ := hp
  refine w325189 (w975957 w387345 ?_ le_rfl ?_)
  · exact w325807.v351515 w351557 w261063 w671969 w783453 hδ2 hc1
  · exact w325807.w595755 w351557 w116903 (by exact_mod_cast hr1) w857782 w287887

end w920300.v599355.w952985
