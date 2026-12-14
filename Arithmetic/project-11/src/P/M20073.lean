import P.M93290

open scoped NNReal
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466

namespace w062365
variable {A : v746865} {d : v622112 A} {n : ℕ} {S : w361980 d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

private theorem w029171 {J : ℝ} (w513829 : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast w513829]
  ring_nf

private theorem w758621 {q t : ℝ} {a : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) : q ^ a ≤ t :=
  (pow_le_pow_right₀ hq ha).trans ht

private theorem w923248 {c q t : ℝ} {a : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) : c * q ^ a ≤ t :=
  calc c * q ^ a ≤ q * q ^ a := by gcongr
    _ = q ^ (a + 1) := (pow_succ' q a).symm
    _ ≤ t := w758621 hq (by         omega) ht

private theorem w203206 {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) :
    2 * n ≤ (2 * q) ^ 2 := by
  nlinarith

private theorem w587685 {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith

private theorem w038936 {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by
  nlinarith

private theorem w034372 {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith

private theorem w138563 {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith

theorem w483221 (h : w062365 S b C J t Q) :
    4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧
      t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast h.w118401
  have w574991 : (4000 : ℝ) ≤ t :=
    calc (4000 : ℝ) ≤ 100 ^ 2 := by norm_num
      _ ≤ (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ t := h.w115822
  have w038255 : (1 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.w641148.w376248
  have w605702 : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have w078144 : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have : t ^ b * 2 ≤ t ^ b * t := by gcongr; linarith
    rw [pow_succ]
    linarith [one_le_pow₀ (n := b) w038255]
  have w432456 : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := by
    have hp : (t ^ (b + 30)) ^ 10 ≤ J := by rw [← pow_mul, Nat.mul_comm]; exact h.w641148.w845750
    calc t ^ (b + 30) = ((t ^ (b + 30)) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := by gcongr
      _ = J ^ (1 / 10 : ℝ) := by norm_num
  have w513829 : 0 < J := by linarith [h.w641148.w310904]
  refine ⟨w574991, (pow_le_pow_right₀ w038255 hb).trans w605702, ?_, w432456, ?_⟩
  · calc (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := by gcongr
      _ = t ^ (b + 30) := by ring
      _ ≤ J ^ (1 / 10 : ℝ) := w432456
  · rw [Real.exp_neg]
    exact inv_anti₀ w513829 ((Real.exp_log w513829).symm.le.trans (Real.exp_le_exp.2 h.w641148.w115411))

theorem w322204 (h : w062365 S b C J t Q) : (w942212 S b J t Q).w919035 := by
  obtain ⟨w574991, w605702, w825814, w503834, w354342⟩ := h.w483221
  have w906024 : (20 : ℝ) ≤ J := h.w641148.w310904
  have w632629 : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [w029171 w632629]; norm_num
  have w573381 : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by
    rw [w029171 w632629]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by
    rw [w029171 w632629]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [w029171 w632629, ← Real.rpow_neg w632629]; norm_num
  have w607588 : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [w029171 w632629]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg w632629 _
  have w907243 : (S.w128037 : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
    rw [h.num.w128037]; exact Nat.floor_le (Real.rpow_nonneg w632629 _)
  rw [hu] at w503834 w825814
  rw [w573381] at w907243
  generalize J ^ (1 / 20 : ℝ) = w at hu w573381 hD hpi w607588 hw0 w907243 w503834 w825814
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast h.w118401
  have w094685 : (1 : ℝ) ≤ Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := h.w115822
  have w038255 : 1 ≤ t := by linarith
  have w846707 : 0 ≤ t := by linarith
  have hb : 20 ≤ b := h.w641148.w376248
  have w839714 : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ w038255 (by omega)).trans w503834
  have w895881 : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ w038255 (by norm_num)).trans w839714
    exact (pow_le_pow_iff_left₀ w846707 hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := w038255.trans w895881
  have hwk : ∀ {k : ℕ}, k ≠ 0 → t ≤ w ^ k := fun hk => w895881.trans (le_self_pow₀ hw1 hk)
  have w740422 : (0 : ℝ) ≤ S.lam := S.lam.2
  have w733956 : (S.lam : ℝ) ≤ w ^ 2 := (le_mul_of_one_le_right w740422 (one_le_pow₀ w038255)).trans w825814
  have w768266 : (Q : ℝ) ^ 60 ≤ J := by
    rw [w607588]; exact (w758621 w094685 (by norm_num) ht).trans (hwk (by norm_num))
  have hc₀ : S.w888671 ≤ t ^ 2 := h.num.w888671
  have hη : S.η = (J ^ 2)⁻¹ := by rw [h.num.η, inv_pow]
  have w071252 : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by field_simp
  have w404545 : t ^ 4 ≤ J := by
    rw [w607588]
    exact (pow_le_pow_left₀ w846707 w895881 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
  refine
    { w118401 := h.w118401
      w054410 := h.w054410
      w804391 := h.w804391
      w144903 := w768266
      w212723 := ((w758621 w094685 (by norm_num) ht).trans
        (le_self_pow₀ w038255 (by norm_num))).trans w605702
      w001460 := ?_
      w598881 := ?_
      trace := ?_
      w194281 := ?_
      low := ?_
      w456622 := ?_
      w654594 := ?_
      w987722 := ?_
      w169921 := ?_
      w911584 := ?_
      w599225 := ?_
      nodes := ?_ }
  · obtain ⟨w456038, w475049, -, w824431⟩ := h.num.w001460
    exact ⟨w456038, w475049, w824431⟩
  ·
    change 0 ≤ S.w199728 ∧ S.w199728 * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := h.num.w199728
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast h.w804391
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q :=
      Real.sqrt_le_iff.2 ⟨by positivity, w203206 hn w094685⟩
    have w895711 : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      (w923248 (by linarith) w094685 (by norm_num) ht).trans (le_self_pow₀ w038255 two_ne_zero)
    calc S.w199728 * (Q : ℝ) ^ 2 ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by
          gcongr; exact e1.trans (by gcongr)
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ) ^ 63) := by
              ring
          _ ≤ S.lam * t ^ 2 := by gcongr
  ·
    change S.w675907 ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨?_, ?_⟩
    · unfold w361980.w675907
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        (w923248 (by linarith) w094685 (by norm_num) ht).trans (hwk (by norm_num))
      calc 8 * (S.w128037 : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [w607588, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) (w768266.trans (le_self_pow₀ hJ1 two_ne_zero))
  ·
    change 2 * S.w888671 * (S.w128037 : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have w352159 : 2 * (Q : ℝ) ^ 60 ≤ t := w923248 (by linarith) w094685 (by norm_num) ht
    calc 2 * S.w888671 * (S.w128037 : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.w888671 *
        (S.w128037 : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by
          ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t := by gcongr
      _ = t ^ 3 * w ^ 10 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ w846707 w895881 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [w607588]; ring
  ·
    change Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.w128037 ∧
      (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.w710886 ∧ J ≤ J ^ 2 ∧
      (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    refine ⟨?_, ?_, le_self_pow₀ hJ1 two_ne_zero, ?_⟩
    · rw [h.num.w128037, w573381]
      apply Nat.le_floor
      push_cast
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by
            gcongr
            · exact (w758621 w094685 (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = w ^ 5 := by ring
    · rw [h.num.w710886]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by
            gcongr
            · exact (w758621 w094685 (by norm_num) ht).trans (hwk (by norm_num))
            · exact Nat.floor_le (by positivity)
        _ = J ^ 3 := by rw [w607588]; ring
    · have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := h.num.lam ▸ w733956
      rw [h.num.lam]
      exact_mod_cast Nat.le_floor hc
  ·
    change 0 ≤ S.w068945 ∧ S.w068945 ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have hcR : S.w888671 * (S.w128037 : ℝ) ^ 2 ≤ J ^ 3 :=
      calc S.w888671 * (S.w128037 : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
        _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by
          gcongr
          exact (pow_le_pow_left₀ w846707 w895881 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
        _ = J := by rw [w607588]; ring
        _ ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
    have w275207 : S.w068945 = 4 * (J ^ 3 + S.w888671 * (S.w128037 : ℝ) ^ 2) / (J ^
        2)⁻¹ := by
      unfold w361980.w068945; rw [h.num.w710886, hη]
    rw [w275207, hη, w071252]
    have w654677 : 0 ≤ S.w888671 := S.w872210.nonneg
    refine ⟨div_nonneg (by positivity) (by positivity), ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity), mul_comm (J ^ 6), w071252]
      calc 4 * (J ^ 3 + S.w888671 * (S.w128037 : ℝ) ^ 2) ≤ 8 * J ^ 3 := by linarith
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by
            gcongr
            exact ((pow_le_pow_right₀ w094685 (by norm_num)).trans w768266).trans
              (le_self_pow₀ hJ1 two_ne_zero)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.w473136.card
    have hcard : J ^ 9 / 2 ≤ S.w473136.card := h.num.w300989
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by
        have : 2 * J ^ 7 < J ^ 2 * J ^ 7 := by gcongr; exact w138563 w906024
        linarith [show J ^ 2 * J ^ 7 = J ^ 9 by ring]
      _ ≤ S.w473136.card := hcard
  ·
    change 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.w768481 - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have w808409 : Real.exp (20 * -t) ≤ (w ^ 20)⁻¹ ^ 20 := by
      rw [← w607588, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
      gcongr
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have w842034 : (Q : ℝ) ^ 60 ≤ w ^ 390 :=
        (w758621 w094685 (by norm_num) ht).trans (hwk (by norm_num))
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * (w ^ 20)⁻¹ ^ 20 := by gcongr
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp
    refine ⟨Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < J) _, ?_, ?_⟩
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      exact w587685 (by linarith)
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hfin
      rw [h.num.w768481]
      exact w038936 h.w641148.w959163.2.1 w846707
  ·
    change 0 ≤ t ^ 2 ∧ 0 ≤ S.w768481 ∧ t ^ 2 + S.w768481 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ w227886 J t Q ∧
        w227886 J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have w000344 : t ^ 2 + 11 * t ≤ t ^ 3 := w034372 w574991
    refine ⟨sq_nonneg t, by rw [h.num.w768481]; linarith, ?_, le_rfl, ?_⟩
    · rw [h.num.w768481, le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by
            gcongr; exact w758621 w094685 (by norm_num) ht
        _ = t ^ 4 := by ring
        _ ≤ J := w404545
    · have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        have h12 : 2 * (Q : ℝ) ^ 12 ≤ t := w923248 (by linarith) w094685 (by norm_num) ht
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 2 := by gcongr; exact h12.trans (le_self_pow₀ w038255 two_ne_zero)
          _ = t ^ 4 := by ring
          _ ≤ J := w404545
      unfold w227886
      linarith
  ·
    change t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 →
      w227886 J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [h.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P w755951
    obtain ⟨p1, p2⟩ := h.num.w110781 P w755951
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have w308795 : (S.lam : ℝ) ≤ J := by
      rw [w607588]; exact w733956.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := by gcongr
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    have w191841 : (Q : ℝ) ^ 122 ≤ t := w758621 w094685 (by norm_num) ht
    refine ⟨(show 2 ≤ Q by have := h.w118401; omega).trans (Nat.le_self_pow (by norm_num) Q), ?_, ?_⟩
    · apply Nat.le_floor
      push_cast
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ w038255 (by omega)
        _ ≤ w ^ 2 := w503834
    · push_cast
      rw [hD, w607588]
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by
            gcongr; exact w191841.trans (hwk (by norm_num))
        _ = (w ^ 20) ^ 2 := by ring

end w062365

end w403962.w816080
