import P.M74246
import P.M66878

open scoped NNReal
noncomputable section
namespace w439130.E.w816080
open w357961

theorem w029171 {J : ℝ} (w513829 : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast w513829]
  congr 1
  ring

theorem w068064 {c q t w : ℝ} {a k : ℕ} (hc : c ≤ q) (hq : 1 ≤ q) (ha : a < 200)
    (ht : q ^ 200 ≤ t) (w895881 : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : c * q ^ a ≤ w ^ k :=
  calc c * q ^ a ≤ q * q ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = q ^ (a + 1) := by ring
    _ ≤ q ^ 200 := pow_le_pow_right₀ hq (by omega)
    _ ≤ t := ht
    _ ≤ w := w895881
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem w508524 {q t w : ℝ} {a k : ℕ} (hq : 1 ≤ q) (ha : a ≤ 200)
    (ht : q ^ 200 ≤ t) (w895881 : t ≤ w) (hw : 1 ≤ w) (hk : k ≠ 0) : q ^ a ≤ w ^ k :=
  calc q ^ a ≤ q ^ 200 := pow_le_pow_right₀ hq ha
    _ ≤ t := ht
    _ ≤ w := w895881
    _ ≤ w ^ k := le_self_pow₀ hw hk

theorem w203206 {n q : ℝ} (hn : n ≤ q) (hq : 1 ≤ q) : 2 * n ≤ (2 * q) ^ 2 := by nlinarith

theorem w587685 {t : ℝ} (ht : 20 ≤ t) : -t ^ 2 ≤ 20 * -t := by nlinarith

theorem w038936 {n t : ℝ} (h : 11 * n + 20 ≤ t) (ht : 0 ≤ t) :
    n * (11 * t) - t ^ 2 ≤ 20 * -t := by nlinarith

theorem w034372 {t : ℝ} (ht : 4000 ≤ t) : t ^ 2 + 11 * t ≤ t ^ 3 := by nlinarith

theorem w138563 {J : ℝ} (h : 20 ≤ J) : 2 < J ^ 2 := by nlinarith

theorem w509832 : w961971 := by
  intro _ pb A d n S b C J t Q hP
  obtain ⟨w574991, w605702, w825814, w503834, w354342⟩ := pb S b C J t Q hP
  have w906024 : (20 : ℝ) ≤ J := hP.w641148.w144903
  have w632629 : 0 ≤ J := by linarith
  have w281186 : 0 < J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hu : J ^ (1 / 10 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 2 := by rw [w029171 w632629]; norm_num
  have w573381 : J ^ (1 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 5 := by rw [w029171 w632629]; norm_num
  have hD : J ^ (5 / 4 : ℝ) = (J ^ (1 / 20 : ℝ)) ^ 25 := by rw [w029171 w632629]; norm_num
  have hpi : J ^ (-1 / 2 : ℝ) = ((J ^ (1 / 20 : ℝ)) ^ 10)⁻¹ := by
    rw [w029171 w632629, ← Real.rpow_neg w632629]; norm_num
  have w607588 : J = (J ^ (1 / 20 : ℝ)) ^ 20 := by rw [w029171 w632629]; norm_num
  have hw0 : 0 ≤ J ^ (1 / 20 : ℝ) := Real.rpow_nonneg w632629 _
  have hρ : (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ J ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg w632629 _)
  have w907243 : (S.w392597 : ℝ) ≤ J ^ (1 / 4 : ℝ) := by rw [hP.num.w392597]; exact Nat.floor_le (Real.rpow_nonneg w632629 _)
  rw [hu] at hρ w503834 w825814
  rw [w573381] at w907243
  generalize J ^ (1 / 20 : ℝ) = w at hu w573381 hD hpi w607588 hw0 hρ w907243 w503834 w825814
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hP.w118401
  have w094685 : (1 : ℝ) ≤ Q := by linarith
  have w190203 : (0 : ℝ) < Q := by linarith
  have ht : (Q : ℝ) ^ 200 ≤ t := hP.w115822
  have w038255 : 1 ≤ t := by linarith
  have w846707 : 0 ≤ t := by linarith
  have hb : 20 ≤ b := hP.w641148.w233750
  have w839714 : t ^ 50 ≤ w ^ 2 := (pow_le_pow_right₀ w038255 (by omega)).trans w503834
  have w895881 : t ≤ w := by
    have h2 : t ^ 2 ≤ w ^ 2 := (pow_le_pow_right₀ w038255 (by norm_num)).trans w839714
    exact (pow_le_pow_iff_left₀ w846707 hw0 (by norm_num)).1 h2
  have hw1 : 1 ≤ w := w038255.trans w895881
  have w398848 : 0 < w := by linarith
  have w740422 : (0 : ℝ) ≤ S.lam := S.lam.2
  have w733956 : (S.lam : ℝ) ≤ w ^ 2 :=
    (le_mul_of_one_le_right w740422 (one_le_pow₀ w038255)).trans w825814
  have w768266 : (Q : ℝ) ^ 200 ≤ J := by
    rw [w607588]; exact w508524 w094685 le_rfl ht w895881 hw1 (by norm_num)
  have hc₀ : S.c₀ ≤ t ^ 2 := hP.num.c₀
  have w654677 : 0 ≤ S.c₀ := S.hA.nonneg
  have hcR : S.c₀ * (S.w392597 : ℝ) ^ 2 ≤ J := by
    have h1 : t ^ 2 ≤ w ^ 10 := (pow_le_pow_left₀ w846707 w895881 2).trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc S.c₀ * (S.w392597 : ℝ) ^ 2 ≤ t ^ 2 * (w ^ 5) ^ 2 := by gcongr
      _ ≤ w ^ 10 * (w ^ 5) ^ 2 := by gcongr
      _ = J := by rw [w607588]; ring
  have hη : S.η = (J ^ 2)⁻¹ := by rw [hP.num.η, inv_pow]
  have w071252 : (J ^ 2)⁻¹ * J ^ 6 = J ^ 4 := by
    rw [inv_mul_eq_div, div_eq_iff (by positivity)]; ring
  have w808409 : Real.exp (20 * -t) ≤ (J⁻¹) ^ 20 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le w354342 20
  refine
    { w118401 := hP.w118401
      w054410 := hP.w054410
      w804391 := hP.w804391
      w144903 := ?_
      w571296 := ?_
      w927159 := ?_
      w417174 := ?_
      tr := ?_
      w894435 := ?_
      low := ?_
      w456622 := ?_
      w654594 := ?_
      w987722 := ?_
      w846178 := ?_
      sizes := ?_
      w247121 := ?_
      nodes := ?_ }
  ·
    show (Q : ℝ) ^ 60 ≤ J
    exact (pow_le_pow_right₀ w094685 (by norm_num)).trans w768266
  ·
    show (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    calc (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ w094685 (by norm_num)
      _ ≤ t := ht
      _ ≤ t ^ 20 := le_self_pow₀ w038255 (by norm_num)
      _ ≤ S.lam := w605702
  · obtain ⟨w456038, w475049, -, w824431⟩ := hP.num.w927159
    exact ⟨w456038, w475049, w824431⟩
  ·
    show 0 ≤ S.w417174 ∧ S.w417174 * (Q : ℝ) ^ 2 ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    obtain ⟨e0, e1⟩ := hP.num.w417174
    refine ⟨e0, ?_⟩
    have hn : (n : ℝ) ≤ Q := by exact_mod_cast hP.w804391
    have hs : √(2 * (n : ℝ)) ≤ 2 * Q := Real.sqrt_le_iff.2 ⟨by positivity, w203206 hn w094685⟩
    have w895711 : 2 * (Q : ℝ) ^ 63 ≤ t ^ 2 :=
      w068064 (by linarith) w094685 (by norm_num) ht le_rfl w038255 (by norm_num)
    calc S.w417174 * (Q : ℝ) ^ 2 ≤ (√(2 * (n : ℝ)) * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (2 * Q * S.lam / t ^ 2) * (Q : ℝ) ^ 2 := by gcongr
      _ ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (Q : ℝ) * S.lam * (Q : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.lam * (2 * (Q : ℝ)     ^ 63) := by ring
          _ ≤ S.lam * t ^ 2 := mul_le_mul_of_nonneg_left w895711 w740422
  ·
    show S.v159054 ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    have w477903 : (Q : ℝ) ^ 60 ≤ J ^ 2 :=
      ((pow_le_pow_right₀ w094685 (by norm_num)).trans w768266).trans (le_self_pow₀ hJ1 (by norm_num))
    refine ⟨?_, ?_⟩
    · unfold w143928.v159054
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h120 : 8 * (Q : ℝ) ^ 120 ≤ w ^ 35 :=
        w068064 (by linarith) w094685 (by norm_num) ht w895881 hw1 (by norm_num)
      calc 8 * (S.w392597 : ℝ) * S.η ≤ 8 * w ^ 5 * (J ^ 2)⁻¹ := by rw [hη]; gcongr
        _ = 8 * w ^ 5 / (w ^ 20) ^ 2 := by rw [w607588, div_eq_mul_inv]
        _ ≤ (1 / (Q : ℝ) ^ 60) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ (by positivity)     (by positivity)]
          calc 8 * w ^ 5 * ((Q : ℝ) ^ 60) ^ 2 = w ^ 5 * (8 * (Q     : ℝ) ^ 120) := by ring
            _ ≤ w ^ 5 * w ^ 35 := by gcongr
            _ = 1 * (w ^ 20) ^ 2 := by ring
    · rw [hη, one_div]
      exact inv_anti₀ (by positivity) w477903
  ·
    show 2 * S.c₀ * (S.w392597 : ℝ) ^ 2 ≤ J / (Q : ℝ) ^ 60
    rw [le_div_iff₀ (by positivity)]
    have w352159 : 2 * (Q : ℝ) ^ 60 ≤ t ^ 1 :=
      w068064 (by linarith) w094685 (by norm_num) ht le_rfl w038255 (by norm_num)
    calc 2 * S.c₀ * (S.w392597 : ℝ) ^ 2 * (Q : ℝ) ^ 60 = S.c₀ * (S.w392597 : ℝ) ^ 2 * (2 * (Q : ℝ) ^ 60) := by ring
      _ ≤ t ^ 2 * (w ^ 5) ^ 2 * t ^ 1 := by gcongr
      _ = w ^ 10 * t ^ 3 := by ring
      _ ≤ w ^ 10 * w ^ 10 := by
        gcongr
        exact (pow_le_pow_left₀ w846707 w895881 3).trans (pow_le_pow_right₀ hw1 (by norm_num))
      _ = J := by rw [w607588]; ring
  ·
    show Q ^ 60 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.w392597 ∧ (Q : ℝ) ^ 60 * (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) * J ^ 2 ≤ S.w806956 ∧
      J ≤ J ^ 2 ∧ (S.lam : ℝ) ≤ (⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ)
    rw [hu]
    have h3 : (Q : ℝ) ^ 60 ≤ w ^ 3 := w508524 w094685 (by norm_num) ht w895881 hw1 (by norm_num)
    have w643135 : (Q : ℝ) ^ 60 ≤ w ^ 18 := w508524 w094685 (by norm_num) ht w895881 hw1 (by norm_num)
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · rw [hP.num.w392597]
      apply Nat.le_floor
      push_cast
      rw [w573381]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℝ) ≤ w ^ 3 * w ^ 2 := by gcongr
        _ = w ^ 5 := by ring
    · rw [hP.num.w806956]
      calc (Q : ℝ) ^ 60 * (⌊w ^ 2⌋₊ : ℕ) * J ^ 2 ≤ (w ^ 18 * w ^ 2) * J ^ 2 := by gcongr
        _ = J * J ^ 2 := by rw [w607588]; ring
        _ = J ^ 3 := by ring
    · rw [hP.num.lam]
      have hc : ((⌈t ^ b⌉₊ : ℕ) : ℝ) ≤ w ^ 2 := hP.num.lam ▸ w733956
      exact_mod_cast Nat.le_floor hc
  ·
    show 0 ≤ S.w456622 ∧ S.w456622 ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * J ^ 2 ≤ S.η * J ^ 6
    have w275207 : S.w456622 = 4 * (J ^ 3 + S.c₀ * (S.w392597 : ℝ) ^ 2) / (J ^ 2)⁻¹ := by
      unfold w143928.w456622; rw [hP.num.w806956, hη]
    refine ⟨?_, ?_, ?_⟩
    · rw [w275207]
      exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg (by positivity)
        (mul_nonneg w654677 (sq_nonneg _)))) (by positivity)
    · rw [w275207, div_le_iff₀ (by positivity), mul_comm (J ^ 6), w071252]
      have w846345 : J ≤ J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
      calc 4 * (J ^ 3 + S.c₀ * (S.w392597 : ℝ) ^ 2) ≤ 4 * (J ^ 3 + J ^ 3) := by gcongr; exact hcR.trans w846345
        _ = 8 * J ^ 3 := by ring
        _ ≤ J * J ^ 3 := by gcongr; linarith
        _ = J ^ 4 := by ring
    · rw [hη, w071252]
      have w739633 : (Q : ℝ) ^ 20 ≤ J ^ 2 :=
        ((pow_le_pow_right₀ w094685 (by norm_num)).trans w768266).trans (le_self_pow₀ hJ1 (by norm_num))
      calc (Q : ℝ) ^ 20 * J ^ 2 ≤ J ^ 2 * J ^ 2 := by gcongr
        _ = J ^ 4 := by ring
  ·
    show (Q : ℝ) ^ 60 * J ^ 6 < S.W.card
    have hcard : J ^ 9 / 2 ≤ S.W.card := hP.num.card
    have w264636 : (Q : ℝ) ^ 60 ≤ J := (pow_le_pow_right₀ w094685 (by norm_num)).trans w768266
    have h2 : 2 * J ^ 7 < J ^ 9 := by
      have hJ2 : (2 : ℝ) < J ^ 2 := w138563 w906024
      calc 2 * J ^ 7 < J ^ 2 * J ^ 7 := mul_lt_mul_of_pos_right hJ2 (by positivity)
        _ = J ^ 9 := by ring
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr
      _ = J ^ 7 := by ring
      _ < J ^ 9 / 2 := by linarith
      _ ≤ S.W.card := hcard
  ·
    show 0 < J ^ (-1 / 2 : ℝ) ∧ (Q : ℝ) ^ 60 * Real.exp (-t ^ 2) ≤ J ^ (-1 / 2 : ℝ) ∧
      (Q : ℝ) ^ 60 * Real.exp (n * S.w794754 - t ^ 2) ≤ J ^ (-1 / 2 : ℝ)
    have hfin : (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ J ^ (-1 / 2 : ℝ) := by
      have w842034 : (Q : ℝ) ^ 60 ≤ w ^ 390 := w508524 w094685 (by norm_num) ht w895881 hw1 (by norm_num)
      have w281603 : w ≠ 0 := w398848.ne'
      calc (Q : ℝ) ^ 60 * Real.exp (20 * -t) ≤ w ^ 390 * ((w ^ 20)⁻¹) ^ 20 := by
            gcongr
            rw [← w607588]; exact w808409
        _ = J ^ (-1 / 2 : ℝ) := by rw [hpi]; field_simp <;> ring
    refine ⟨Real.rpow_pos_of_pos w281186 _, ?_, ?_⟩
    · refine le_trans ?_ hfin
      gcongr
      exact w587685 (by linarith)
    · refine le_trans ?_ hfin
      gcongr
      rw [hP.num.w794754]
      exact w038936 hP.w641148.w115822.2.1 w846707
  ·
    show 0 ≤ t ^ 2 ∧ 0 ≤ S.w794754 ∧ t ^ 2 + S.w794754 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 2 * t ^ 2 ≤ w241240 J t Q ∧ w241240 J t Q ≤ 2 * (J / (Q : ℝ) ^ 12)
    have h4 : t ^ 4 ≤ J := by
      rw [w607588]
      exact (pow_le_pow_left₀ w846707 w895881 4).trans (pow_le_pow_right₀ hw1 (by norm_num))
    have w000344 : t ^ 2 + 11 * t ≤ t ^ 3 := w034372 w574991
    refine ⟨sq_nonneg t, by rw [hP.num.w794754]; linarith, ?_, le_rfl, ?_⟩
    · rw [hP.num.w794754, le_div_iff₀ (by positivity)]
      have w264636 : (Q : ℝ) ^ 60 ≤ t := (pow_le_pow_right₀ w094685 (by norm_num)).trans ht
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ t ^ 3 * t := by gcongr
        _ = t ^ 4 := by ring
        _ ≤ J := h4
    · unfold w241240
      have h12 : 2 * (Q : ℝ) ^ 12 ≤ t ^ 1 :=
        w068064 (by linarith) w094685 (by norm_num) ht le_rfl w038255 (by norm_num)
      have h2t : 2 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 2 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (2 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * t ^ 1 := by gcongr
          _ = t ^ 3 := by ring
          _ ≤ t ^ 4 := pow_le_pow_right₀ w038255 (by norm_num)
          _ ≤ J := h4
      linarith
  ·
    show t ^ 2 ∈ S.sizes ∧ ∀ i : ℕ, i ≤ Q ^ 13 + 1 → w241240 J t Q + i * (J / (Q : ℝ) ^ 13) ∈ S.sizes
    rw [hP.sizes]
    refine ⟨Finset.mem_insert_self _ _, fun i hi => Finset.mem_insert_of_mem ?_⟩
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
  ·
    intro P w755951
    obtain ⟨p1, p2⟩ := hP.num.w247121 P w755951
    refine ⟨?_, p2⟩
    show (S.lam : ℝ) ^ 3 ≤ ((P : ℕ) : ℝ)
    have w308795 : (S.lam : ℝ) ≤ J := by
      rw [w607588]; exact w733956.trans (pow_le_pow_right₀ hw1 (by norm_num))
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ w740422 w308795 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    show 2 ≤ Q ^ 122 ∧ Q ^ 122 * ⌊t ^ (b + 16)⌋₊ ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2
    rw [hu]
    refine ⟨?_, ?_, ?_⟩
    · have hQ : 100 ≤ Q := hP.w118401
      calc 2 ≤ Q := by omega
        _ ≤ Q ^ 122 := Nat.le_self_pow (by norm_num) Q
    · apply Nat.le_floor
      push_cast
      have w191841 : (Q : ℝ) ^ 122 ≤ t := (pow_le_pow_right₀ w094685 (by norm_num)).trans ht
      calc (Q : ℝ) ^ 122 * (⌊t ^ (b + 16)⌋₊ : ℝ) ≤ t * t ^ (b + 16) := by
            gcongr
            exact Nat.floor_le (by positivity)
        _ = t ^ (b + 17) := by ring
        _ ≤ t ^ (b + 30) := pow_le_pow_right₀ w038255 (by omega)
        _ ≤ w ^ 2 := w503834
    · push_cast
      rw [hD, w607588]
      have w147580 : (Q : ℝ) ^ 122 ≤ w ^ 15 := w508524 w094685 (by norm_num) ht w895881 hw1 (by norm_num)
      calc (Q : ℝ) ^ 122 * w ^ 25 ≤ w ^ 15 * w ^ 25 := by gcongr
        _ = (w ^ 20) ^ 2 := by ring

end w439130.E.w816080
