module

public import P.M85473
public import P.M14356
public import P.M42866
public import P.M22799
public import P.M94472
public import P.M17759
public import P.M99065
public import P.M20456
public import P.M58109
public import P.M89077
public import P.M37888
public import P.M36043
public import P.M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w665872.w367544 (E : w541013 L) : (E.A : ℝ) = E.g.β * E.Z := by
  unfold w541013.A
  exact Real.coe_toNNReal _ (mul_nonneg E.g.w751549.le (le_trans (by norm_num) E.w472339))

theorem w665872.w595755 (E : w541013 L) (k : ℕ) :
    (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + 2 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.w751549
  have he : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos w019127 k)
  set w174531 : ℝ := E.Z⁻¹ with hzi
  have w167897 : 0 < w174531 := inv_pos.mpr w019127
  have w457032 : w174531 ≤ 1 / 100 := by
    rw [hzi]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have w769524 : E.Z * w174531 = 1 := mul_inv_cancel₀ w019127.ne'
  have hw : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * w174531 * w174531 := by
    rw [hzi, pow_add, mul_inv, pow_two, mul_inv]; ring
  rw [w665872.w367544, hw]
  have w387345 : w174531 + 2 * (w174531 * w174531) ≤ 1 := by nlinarith
  have hbe : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have h1 : E.g.β * E.Z * ((E.Z ^ k)⁻¹ * w174531 * w174531) = E.g.β * (E.Z ^ k)⁻¹ * w174531 := by
    linear_combination (E.g.β * (E.Z ^ k)⁻¹ * w174531) * w769524
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left w387345 hbe]

theorem w665872.w320752 {K : Type} [Field K] {N : w322504.{0} K} {ξ α k ζ : N.F} {t : ℝ≥0} (ht : 1 ≤ t)
    {e R : ℝ} (he : 0 ≤ e) (hR : 0 ≤ R) (hd : dist ξ α ≤ w225675 k) (hk : w225675 k ^ 2 - e ≤ w530770 ξ k)
    (hα : w530770 α (ζ ⊞₂ t • k) ≤ (1 + t) * e + R * e) :
    w530770 ξ ζ ≤ w530770 k ζ + w225675 ζ ^ 2 / (2 * t) + 2 * t * ((2 + R) * e) := by
  have w846707 : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos ht
  have w038255 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine w920300.w379801.w747061 w846707 hd ?_ ?_
  · nlinarith [mul_nonneg hR he]
  · have h := mul_nonneg (sub_nonneg.2 w038255) (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + R) he)
    nlinarith

theorem w665872.w400090 {D W : ℝ} (hD : 1 ≤ D) (hW : 1 ≤ W) :
    (D ^ 3 * W ^ 2)⁻¹ + D ^ 2 / (2 * (D ^ 2 * W)) + 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) ≤
      8 * W⁻¹ := by
  have hD0 : 0 < D := by linarith
  have w547309 : 0 < W := by linarith
  have w453659 : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD
  have h1 : (D ^ 3 * W ^ 2)⁻¹ ≤ W⁻¹ := by
    apply inv_anti₀ w547309
    nlinarith
  have h2 : D ^ 2 / (2 * (D ^ 2 * W)) = W⁻¹ / 2 := by
    field_simp
  have h3 : 2 * (D ^ 2 * W) * ((2 + D) * (D ^ 3 * W ^ 2)⁻¹) = (4 / D + 2) * W⁻¹ := by
    field_simp
    ring
  have h4 : 4 / D ≤ 4 := div_le_self (by norm_num) hD
  have w603770 : 0 ≤ W⁻¹ := by positivity
  rw [h2, h3]
  nlinarith

theorem w665872.w514506 {Z : ℝ} (w512847 : 100 ≤ Z) (N k : ℕ) :
    Z ^ (2 * N + k + 6) = (Z ^ N) ^ 2 * Z ^ (k + 6) ∧ Z ^ (3 * N + 2 * k + 12) = (Z ^ N) ^ 3 * (Z ^ (k + 6)) ^ 2 ∧
      8 * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ ∧ Z * (Z ^ (k + 6))⁻¹ ≤ (Z ^ (k + 2))⁻¹ := by
  have w019127 : 0 < Z := by linarith
  have hW : Z ^ (k + 6) = Z ^ (k + 2) * Z ^ 4 := by rw [← pow_add]
  have hP : 0 < Z ^ (k + 2) := pow_pos w019127 _
  have w019326 : 8 ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) w512847 4]
  have w448580 : Z ≤ Z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) w512847 3]
  refine ⟨by rw [← pow_mul, ← pow_add]; congr 1; ring, by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring, ?_, ?_⟩
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have w376869 : 8 * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact w019326
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left w376869 hi.le]
  · have hi : 0 < (Z ^ (k + 2))⁻¹ := inv_pos.mpr hP
    have h4 : Z * (Z ^ 4)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact w448580
    rw [hW, mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h4 hi.le]

set_option maxHeartbeats 800000 in
theorem w851419 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, (E.A : ℝ) * F.w136254 - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (F.w292559 j) (F.w890725 j) - E.S.b F.w145145 (F.w890725 j) := by
  intro κ k
  obtain ⟨κ', cN, w047677⟩ := w665872.w525529 (L := L) κ
  obtain ⟨w877909, w524708⟩ := w222355 (L := L) κ
  obtain ⟨w894811, w624311⟩ := w669632 (L := L)
  obtain ⟨w970869, w363919⟩ := w641658 (L := L)
  obtain ⟨w593578, hP⟩ := w665872.w769281 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨w192592, w982678⟩ := w976389 hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨w715846, w903072⟩ := w069971 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨w551646, hSt⟩ := w456024 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨w441057, hU⟩ := w575095 (L := L) (κ + 1) (k + 2)
  refine ⟨cN + w877909 + w894811 + w970869 + w593578 + w192592 + w715846 + w551646 + w441057, fun E hE F hM j => ?_⟩
  have w034648 : ∀ c', c' ≤ cN + w877909 + w894811 + w970869 + w593578 + w192592 + w715846 + w551646 + w441057 → E.v364617 c' := fun _ h => hE.mono h
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w019127 : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨w194551, hpow2, w418956, w067157⟩ := w665872.w514506 w512847 N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, -, hnp, -⟩ := w047677 E (w034648 cN (by omega)) F hM
  obtain ⟨w347133, -, -, -⟩ := w363919 E (w034648 w970869 (by omega)) F
  have w183050 : E.w323743 F.m F.w456816 F.q := w347133 F.w456816 (by simp) F.q (by simp)
  have w296595 : E.w323743 F.m F.s F.q := w347133 F.s (by simp) F.q (by simp)
  obtain ⟨-, -, -, w600717, -⟩ := w183050
  obtain ⟨-, -, -, w692265, -⟩ := w296595
  have hC := w524708 E (w034648 w877909 (by omega)) F hM 1 le_rfl
  rw [F.w952264] at hC
  obtain ⟨-, w819175, w929843⟩ := hC
  have hs1 : (Pi.single j (1 : ℝ≥0) : Fin F.M → ℝ≥0) ≤ 1 := by
    intro i; simp only [Pi.one_apply, Pi.single_apply]; split_ifs <;> simp
  have w960916 := w524708 E (w034648 w877909 (by omega)) F hM (Pi.single j 1) hs1
  rw [F.w692985 j] at w960916
  obtain ⟨-, w071316, -⟩ := w960916
  have w047586 : w225675 (F.w292559 j) = F.v990159 := w624311 E (w034648 w894811 (by omega)) F j
  obtain ⟨w280707, -⟩ := hP E (w034648 w593578 (by omega)) F hM
  have w819644 := w280707 j
  have hu0 : (F.p ⊞₂ F.w292559 j).v463997 = 0 := by rw [w560912.w115079, hp0, w071316, add_zero]
  have hpi := w903072 E (w034648 w715846 (by omega)) F hM j
  obtain ⟨tt, w654578⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have w862656 : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, w654578]; exact one_le_pow₀ w081952
  have w515705 : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ w081952 (by omega))
  have hpb := w982678 E (w034648 w192592 (by omega)) F w515705 j tt w862656 w654578.le
  have hwt : (fun i : Fin F.M => if i = j then (1 : ℝ≥0) else (1 + tt)⁻¹) ≤ 1 := by
    intro i
    simp only [Pi.one_apply]
    split_ifs
    · exact le_rfl
    · exact inv_le_one_of_one_le₀ le_self_add
  have hst := hSt E (w034648 w551646 (by omega)) F hM F.w456816 F.s _ w600717 w692265 (w349815 F).2.1 (fun _ _ _ => le_rfl) hwt
  have hst' : w530770 (E.S.v040221 F.p) (E.S.v040221 (F.w351293 fun i => if i = j then 1 else (1 + tt)⁻¹)) ≤
      (E.Z ^ (3 * N + 2 * k + 12))⁻¹ := hst
  have hx : F.w890725 j = E.S.v885041 (E.A • (F.p ⊞₂ F.w292559 j)) := rfl
  have h2 := hU E (w034648 w441057 (by omega)) F.C (F.p ⊞₂ F.w292559 j) w819175 hu0 w929843
  rw [← hx] at h2
  have hb : w530770 (F.w292559 j).w219048 (E.A • (F.p ⊞₂ F.w292559 j)).w219048 ≤ E.S.b (F.w292559 j) (F.w890725 j) :=
    (E.S.v485645.w429547 _ _).1
  rw [w883580.w738729 w071316, w560912.w500733, w883580.w738729 hu0, w659468] at hb
  have w046396 := w828581 (F.w292559 j) F.p (F.w292559 j)
  rw [w206583, w047586] at w046396
  have w738434 : E.S.b F.w145145 (F.w890725 j) = (F.M : ℝ)⁻¹ * E.S.b F.C (F.w890725 j) := by
    have h := E.S.v485645.w110835 ((F.M : ℝ≥0)⁻¹) 0 F.C (F.w890725 j)
    rw [w560912.w352774] at h
    simpa [w958371.w145145] using h
  have hd : dist (E.S.v040221 (F.p ⊞₂ F.w292559 j)) (E.S.v040221 F.p) ≤ w225675 (E.S.v040221 (F.w292559 j)) := by
    calc _ ≤ dist (F.p ⊞₂ F.w292559 j) F.p := w920300.w379801.w704844.w167573 E.S _ _
      _ = w225675 (F.w292559 j) := by rw [dist_comm, w809199]
      _ = _ := (w920300.w379801.w704844.w659298 E.S _).symm
  have w058584 := w964170.w049843 E.S (F.w292559 j) F.p
  rw [w661912 (F.w292559 j) F.p] at w058584
  have w674743 : w225675 F.C ≤ E.Z ^ N := w929843.trans (pow_le_pow_right₀ w081952 (by omega))
  have w808105 : w225675 F.p ≤ E.Z ^ N := hnp.trans (pow_le_pow_right₀ w081952 (by omega))
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ w081952
  have w537358 : (1 : ℝ) ≤ W := one_le_pow₀ w081952
  have w453659 : (1 : ℝ) ≤ D ^ 3 := one_le_pow₀ hD1
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have w706962 : e ≤ W⁻¹ := by
    rw [heq]
    exact inv_anti₀ (by positivity)
      ((le_self_pow₀ w537358 (by norm_num : (2 : ℕ) ≠ 0)).trans (le_mul_of_one_le_left (by positivity) w453659))
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have w814361 : 0 ≤ E.g.β := E.g.w751549.le
  have hk : w225675 (E.S.v040221 (F.w292559 j)) ^ 2 - e ≤ w530770 (E.S.v040221 (F.p ⊞₂ F.w292559 j)) (E.S.v040221 (F.w292559 j)) := by
    rw [w920300.w379801.w704844.w659298 E.S]
    linarith
  have hα : w530770 (E.S.v040221 F.p) (E.S.v040221 F.C ⊞₂ tt • E.S.v040221 (F.w292559 j)) ≤ (1 + tt) * e + D * e := by
    have h1 := w357961.w903466.w000746 (E.S.v040221 F.p) (E.S.v040221 F.C ⊞₂ tt • E.S.v040221 (F.w292559 j))
      ((1 + tt) • E.S.v040221 (F.w351293 fun i => if i = j then 1 else (1 + tt)⁻¹))
    rw [w659468] at h1
    have w448925 : w225675 (E.S.v040221 F.p) ≤ D := by rw [w920300.w379801.w704844.w659298 E.S]; exact w808105
    have h3 := mul_le_mul w448925 hpb dist_nonneg (by positivity)
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := w665872.w320752 (ξ := E.S.v040221 (F.p ⊞₂ F.w292559 j)) (α := E.S.v040221 F.p)
    (k := E.S.v040221 (F.w292559 j)) (ζ := E.S.v040221 F.C) w862656 he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [w654578, w194551] at hcone
  have w677470 : w225675 (E.S.v040221 F.C) ^ 2 ≤ D ^ 2 := by
    rw [w920300.w379801.w704844.w659298 E.S]
    exact pow_le_pow_left₀ (w603083 _) w674743 2
  have hq : w225675 (E.S.v040221 F.C) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right w677470 (by positivity)
  have w105005 := w665872.w400090 hD1 w537358
  rw [← heq] at w105005
  have w785134 : w530770 (E.S.v040221 (F.w292559 j)) (E.S.v040221 F.C) ≤ F.v990159 ^ 2 + e := by rw [w044525]; exact hpi
  have hI : w530770 (E.S.v040221 F.C) (E.S.v040221 (F.p ⊞₂ F.w292559 j)) ≤ F.v990159 ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [w044525]
    linarith
  have w190548 : (E.A : ℝ) * e ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by
    rw [w665872.w367544]
    have h1 : E.Z * e ≤ E.Z * W⁻¹ := mul_le_mul_of_nonneg_left w706962 w019127.le
    have := mul_le_mul_of_nonneg_left (h1.trans w067157) w814361
    linarith
  have w800715 : (E.A : ℝ) * F.v990159 ^ 2 - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤ E.S.b (F.w292559 j) (F.w890725 j) := by
    have := mul_le_mul_of_nonneg_left (show F.v990159 ^ 2 - e ≤ w530770 (F.w292559 j) (F.p ⊞₂ F.w292559 j) by linarith) ha0
    linarith
  have w032394 := w665872.w595755 E k
  rw [w738434]
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.w392930
  have w580534 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
  have w440303 : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have w381221 : E.S.b F.C (F.w890725 j) ≤ (E.A : ℝ) * F.v990159 ^ 2 + ((E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹) := by
    have := mul_le_mul_of_nonneg_left hI ha0
    linarith
  have hMb := mul_le_mul_of_nonneg_left w381221 w580534
  have hM2 := mul_le_mul_of_nonneg_right w440303
    (show 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ + E.g.β * (E.Z ^ (k + 2))⁻¹ by positivity)
  have hρ : (E.A : ℝ) * F.w136254 = (E.A : ℝ) * F.v990159 ^ 2 - (F.M : ℝ)⁻¹ * ((E.A : ℝ) * F.v990159 ^ 2) := by
    simp only [w958371.w136254]; ring
  rw [hρ]
  linarith

set_option maxHeartbeats 800000 in
theorem w052802 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
      E.S.b F.w660904 F.x' ≤ (E.A : ℝ) * w225675 F.w660904 ^ 2 + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨κ', cN, w047677⟩ := w665872.w525529 (L := L) κ
  obtain ⟨w877909, w524708⟩ := w222355 (L := L) κ
  obtain ⟨w970869, w363919⟩ := w641658 (L := L)
  obtain ⟨w593578, hP⟩ := w665872.w769281 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨w745396, w006910⟩ := w635189 hH (2 * (κ' + κ + 1) + k + 6) (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨w551646, hSt⟩ := w456024 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨w015418, w768970⟩ := w915326 hH κ (3 * (κ' + κ + 1) + 2 * k + 12)
  obtain ⟨w441057, hU⟩ := w575095 (L := L) κ' (k + 2)
  refine ⟨cN + w877909 + w970869 + w593578 + w745396 + w551646 + w015418 + w441057, fun E hE F hM => ?_⟩
  have w034648 : ∀ c', c' ≤ cN + w877909 + w970869 + w593578 + w745396 + w551646 + w015418 + w441057 → E.v364617 c' := fun _ h => hE.mono h
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := by linarith
  have w019127 : (0 : ℝ) < E.Z := by linarith
  set N := κ' + κ + 1 with hN
  obtain ⟨w194551, hpow2, w418956, w067157⟩ := w665872.w514506 w512847 N k
  set a := 2 * N + k + 6 with ha
  obtain ⟨hp0, w276530, hnp, w823462⟩ := w047677 E (w034648 cN (by omega)) F hM
  obtain ⟨w347133, -, -, -⟩ := w363919 E (w034648 w970869 (by omega)) F
  have w183050 : E.w323743 F.m F.w456816 F.q := w347133 F.w456816 (by simp) F.q (by simp)
  obtain ⟨-, -, -, w600717, -⟩ := w183050
  have w554065 : (fun _ : Fin F.M => (F.M : ℝ≥0)⁻¹) ≤ 1 := fun _ =>
    inv_le_one_of_one_le₀ (by exact_mod_cast F.w392930)
  have w906346 := w524708 E (w034648 w877909 (by omega)) F hM _ w554065
  rw [F.w299713] at w906346
  obtain ⟨-, w557209, w663092⟩ := w906346
  obtain ⟨-, w343293⟩ := hP E (w034648 w593578 (by omega)) F hM
  have hu0 : (F.p ⊞₂ F.w145145).v463997 = 0 := by rw [w560912.w115079, hp0, w557209, add_zero]
  have hpy := (w768970 E (w034648 w015418 (by omega)) F hM).1
  obtain ⟨tt, w654578⟩ : ∃ tt : ℝ≥0, (tt : ℝ) = E.Z ^ a := ⟨⟨E.Z ^ a, by positivity⟩, rfl⟩
  have w862656 : 1 ≤ tt := by rw [← NNReal.coe_le_coe, NNReal.coe_one, w654578]; exact one_le_pow₀ w081952
  have w515705 : (F.M : ℝ) ≤ E.Z ^ a := hM.trans (pow_le_pow_right₀ w081952 (by omega))
  obtain ⟨w978027, w060320, w530985⟩ := w006910 E (w034648 w745396 (by omega)) F w515705 tt w862656 w654578.le
  have hu1 : tt / (1 + tt) ≤ 1 := by rw [div_le_one (by positivity)]; exact le_add_self
  have w679279 : w354910.w662836 E.g F.m ((tt / (1 + tt)) • F.w456816) := w122085 w600717 hu1
  have hUS : ∀ τ j μ, ((tt / (1 + tt)) • F.w456816) τ j μ ≤ F.s τ j μ := by
    intro τ j μ
    have h1 := (w349815 F).2.1 τ j μ
    calc ((tt / (1 + tt)) • F.w456816) τ j μ = (tt / (1 + tt)) * F.w456816 τ j μ := rfl
      _ ≤ 1 * F.w456816 τ j μ := mul_le_mul_of_nonneg_right hu1 zero_le
      _ = F.w456816 τ j μ := one_mul _
      _ ≤ F.s τ j μ := h1
  have hst := hSt E (w034648 w551646 (by omega)) F hM _ _ _ w679279 w060320 hUS w530985 w554065
  rw [F.w299713] at hst
  have hx : F.x' = E.S.v885041 (E.A • (F.p ⊞₂ F.w145145)) := rfl
  have h2 := hU E (w034648 w441057 (by omega)) F.w660904 (F.p ⊞₂ F.w145145) w276530 hu0 w823462
  rw [← hx] at h2
  have hd : dist (E.S.v040221 (F.p ⊞₂ F.w145145)) (E.S.v040221 F.w145145) ≤ w225675 (E.S.v040221 F.p) := by
    calc _ ≤ dist (F.p ⊞₂ F.w145145) F.w145145 := w920300.w379801.w704844.w167573 E.S _ _
      _ = w225675 F.p := by rw [w661912, dist_comm, w809199]
      _ = _ := (w920300.w379801.w704844.w659298 E.S _).symm
  have w058584 := w964170.w049843 E.S F.p F.w145145
  have w648617 : w225675 F.w145145 ≤ E.Z ^ N := w663092.trans (pow_le_pow_right₀ w081952 (by omega))
  have w740423 : w225675 F.w660904 ≤ E.Z ^ N := w823462.trans (pow_le_pow_right₀ w081952 (by omega))
  set MX := E.ℛ.w293067 ((tt / (1 + tt)) • F.w456816) F.q F.X ⊞₂
    w381257 Finset.univ fun k => E.ℛ.w293067 (F.w392675 (tt / (1 + tt))) F.q₁ (F.w220291 k) with w754126
  set e := (E.Z ^ (3 * N + 2 * k + 12))⁻¹ with he
  set D := E.Z ^ N with hD
  set W := E.Z ^ (k + 6) with hW
  have he0 : 0 ≤ e := by positivity
  have hD1 : (1 : ℝ) ≤ D := one_le_pow₀ w081952
  have w537358 : (1 : ℝ) ≤ W := one_le_pow₀ w081952
  have heq : e = (D ^ 3 * W ^ 2)⁻¹ := by rw [he, hpow2]
  have ha0 : (0 : ℝ) ≤ E.A := NNReal.coe_nonneg _
  have w814361 : 0 ≤ E.g.β := E.g.w751549.le
  have hk : w225675 (E.S.v040221 F.p) ^ 2 - e ≤ w530770 (E.S.v040221 (F.p ⊞₂ F.w145145)) (E.S.v040221 F.p) := by
    rw [w920300.w379801.w704844.w659298 E.S]
    linarith
  have hα : w530770 (E.S.v040221 F.w145145) (E.S.v040221 F.w660904 ⊞₂ tt • E.S.v040221 F.p) ≤ (1 + tt) * e + D * e := by
    have h1 := w357961.w903466.w000746 (E.S.v040221 F.w145145) (E.S.v040221 F.w660904 ⊞₂ tt • E.S.v040221 F.p) ((1 + tt) • E.S.v040221 MX)
    rw [w659468] at h1
    have w235821 : w225675 (E.S.v040221 F.w145145) ≤ D := by rw [w920300.w379801.w704844.w659298 E.S]; exact w648617
    have h3 := mul_le_mul w235821 w978027 dist_nonneg (by positivity)
    have hst' : w530770 (E.S.v040221 F.w145145) (E.S.v040221 MX) ≤ e := by rw [w044525]; exact hst
    have h4 := mul_le_mul_of_nonneg_left hst' (show (0 : ℝ) ≤ ((1 + tt : ℝ≥0) : ℝ) by positivity)
    push_cast at h1 h4 ⊢
    linarith
  have hcone := w665872.w320752 (ξ := E.S.v040221 (F.p ⊞₂ F.w145145)) (α := E.S.v040221 F.w145145)
    (k := E.S.v040221 F.p) (ζ := E.S.v040221 F.w660904) w862656 he0 (by positivity : (0 : ℝ) ≤ D) hd hk hα
  rw [w654578, w194551] at hcone
  have w989767 : w225675 (E.S.v040221 F.w660904) ^ 2 ≤ D ^ 2 := by
    rw [w920300.w379801.w704844.w659298 E.S]
    exact pow_le_pow_left₀ (w603083 _) w740423 2
  have hq : w225675 (E.S.v040221 F.w660904) ^ 2 / (2 * (D ^ 2 * W)) ≤ D ^ 2 / (2 * (D ^ 2 * W)) :=
    div_le_div_of_nonneg_right w989767 (by positivity)
  have w105005 := w665872.w400090 hD1 w537358
  rw [← heq] at w105005
  have hI : w530770 (E.S.v040221 F.w660904) (E.S.v040221 (F.p ⊞₂ F.w145145)) ≤ w225675 F.w660904 ^ 2 + (E.Z ^ (k + 2))⁻¹ := by
    rw [w044525]
    linarith
  have w032394 := w665872.w595755 E k
  have hw0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have hAI := mul_le_mul_of_nonneg_left hI ha0
  have w088162 : 0 ≤ (E.A : ℝ) * (E.Z ^ (k + 2))⁻¹ := by positivity
  have w557776 : 0 ≤ E.g.β * (E.Z ^ (k + 2))⁻¹ := by positivity
  linarith

end w920300.w541013

end
