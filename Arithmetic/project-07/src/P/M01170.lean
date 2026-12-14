module
public import P.M88718

@[expose] public section

namespace w439130.v648205.w626428.w301029

open Finset Real Chebyshev

noncomputable def w782997 (x : ℝ) : ℝ := ∑ n ∈ Ioc 0 ⌊x⌋₊ with IsPrimePow n, log n

theorem w959561 {x : ℝ} (hx : 0 ≤ x) :
    w782997 x = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, (k : ℝ) * θ (x ^ ((1 : ℝ) / k)) := by
  rw [w782997, sum_PrimePow_eq_sum_sum _ hx]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [theta, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  push_cast
  rw [Real.log_pow]

theorem w081782 {x : ℝ} (hx : 2 ≤ x) :
    w782997 x ≤ log 4 * x + log x / log 2 * (2 * √x * log x) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hK1 : 1 ≤ ⌊log x / log 2⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (log_pos one_lt_two), one_mul]
    exact log_le_log two_pos hx
  have w182131 : (⌊log x / log 2⌋₊ : ℝ) ≤ log x / log 2 :=
    Nat.floor_le (div_nonneg (log_nonneg (by linarith)) (log_nonneg one_le_two))
  have hsplit : ψ x - θ x = ∑ k ∈ Ioc 1 ⌊log x / log 2⌋₊, θ (x ^ ((1 : ℝ) / k)) := by
    rw [psi_eq_theta_add_sum_theta hx, add_sub_cancel_left]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [mem_Icc, mem_Ioc]
    omega
  have hsum : ∑ k ∈ Ioc 1 ⌊log x / log 2⌋₊, (k : ℝ) * θ (x ^ ((1 : ℝ) / k)) ≤
      log x / log 2 * (2 * √x * log x) := by
    calc _ ≤ ∑ k ∈ Ioc 1 ⌊log x / log 2⌋₊, (⌊log x / log 2⌋₊ : ℝ) * θ (x ^ ((1 : ℝ) / k)) := by
          refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (theta_nonneg _)
          exact_mod_cast (mem_Ioc.mp hk).2
      _ = (⌊log x / log 2⌋₊ : ℝ) * (ψ x - θ x) := by rw [hsplit, mul_sum]
      _ ≤ log x / log 2 * (2 * √x * log x) :=
          mul_le_mul w182131 (psi_sub_theta_le (by linarith)) (sub_nonneg.mpr (theta_le_psi x))
            (div_nonneg (log_nonneg (by linarith)) (log_nonneg one_le_two))
  rw [w959561 hx0, ← add_sum_Ioc_eq_sum_Icc hK1]
  simp only [Nat.cast_one, div_one, rpow_one, one_mul]
  exact add_le_add (theta_le_log4_mul_x hx0) hsum

theorem w365989 {x : ℝ} (hx : 0 ≤ x) :
    w782997 x ≤ (log 4 + 32 / log 2) * x := by
  have w667311 : 0 < log 2 := log_pos one_lt_two
  have w040100 : 0 < log 4 := log_pos (by norm_num)
  rcases lt_or_ge x 2 with h | h
  · have hz : w782997 x = 0 := by
      refine sum_eq_zero fun n hn ↦ ?_
      have hn' := mem_Ioc.mp (mem_filter.mp hn).1
      have hf : ⌊x⌋₊ < 2 := (Nat.floor_lt hx).mpr (by exact_mod_cast h)
      obtain rfl : n = 1 := by omega
      simp
    rw [hz]
    positivity
  · have w262360 : 0 ≤ log x := log_nonneg (by linarith)
    have hL : log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
      calc log x ≤ x ^ ((1 : ℝ) / 4) / (1 / 4) := log_le_rpow_div hx (by norm_num)
        _ = 4 * x ^ ((1 : ℝ) / 4) := by ring
    have h4 : (x ^ ((1 : ℝ) / 4)) ^ 2 = √x := by
      rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx]
      norm_num
    have hsq : log x ^ 2 ≤ 16 * √x := by
      calc log x ^ 2 ≤ (4 * x ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ w262360 hL 2
        _ = 16 * √x := by rw [mul_pow, h4]; norm_num
    calc w782997 x ≤ log 4 * x + log x / log 2 * (2 * √x * log x) :=
          w081782 h
      _ = log 4 * x + 2 / log 2 * (log x ^ 2 * √x) := by ring
      _ ≤ log 4 * x + 2 / log 2 * (16 * √x * √x) := by
          gcongr
      _ = (log 4 + 32 / log 2) * x := by rw [mul_assoc 16, mul_self_sqrt hx]; ring

theorem w524278 {q : ℕ} {χ : DirichletCharacter ℤ q} {m p : ℕ} (h : w566262 χ m)
    (hp : p.Prime) : w566262 χ (m / p ^ m.factorization p) := by
  refine ⟨Nat.div_pos (Nat.le_of_dvd h.1 (Nat.ordProj_dvd m p)) (pow_pos hp.pos _),
    fun l hl hχ ↦ ?_⟩
  rw [Nat.factorization_ordCompl, Finsupp.erase_apply]
  split_ifs
  · exact ⟨0, rfl⟩
  · exact h.2 l hl hχ

def w458993 (x : Σ _ : ℕ, ℕ) : ℕ × ℕ :=
  (x.1 / x.2 ^ x.1.factorization x.2, x.2 ^ x.1.factorization x.2)

noncomputable def w176423 (M : ℕ) (y : ℕ × ℕ) : ℝ :=
  if IsPrimePow y.2 ∧ y.1 * y.2 ≤ M then log y.2 else 0

theorem w959417 (T U : Finset ℕ) (M : ℕ) (hT : ∀ m ∈ T, 0 < m ∧ m ≤ M)
    (hU : ∀ m ∈ T, ∀ p, p.Prime → p ∣ m → m / p ^ m.factorization p ∈ U)
    (w416294 : ∀ n ∈ U, 0 < n) :
    ∑ m ∈ T, log m ≤ ∑ n ∈ U, w782997 ((M : ℝ) / n) := by
  have hnn : ∀ y, 0 ≤ w176423 M y := fun y ↦ by
    unfold w176423
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_refl 0
  have w573381 : ∀ {m p : ℕ}, p ∈ m.primeFactors → m.factorization p ≠ 0 := fun hp ↦
    Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  calc ∑ m ∈ T, log m = ∑ x ∈ T.sigma fun m ↦ m.primeFactors, w176423 M (w458993 x) := by
        rw [sum_sigma]
        refine sum_congr rfl fun m hm ↦ ?_
        rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
        refine sum_congr rfl fun p hp ↦ ?_
        have hmul : m / p ^ m.factorization p * p ^ m.factorization p = m := by
          rw [mul_comm]
          exact Nat.ordProj_mul_ordCompl_eq_self m p
        have hc : IsPrimePow (w458993 ⟨m, p⟩).2 ∧
            (w458993 ⟨m, p⟩).1 * (w458993 ⟨m, p⟩).2 ≤ M := by
          simp only [w458993]
          exact ⟨(Nat.prime_of_mem_primeFactors hp).isPrimePow.pow (w573381 hp), hmul.symm ▸ (hT m hm).2⟩
        simp only [w176423, hc, and_self, ↓reduceIte]
        simp only [w458993]
        push_cast
        rw [Real.log_pow]
    _ = ∑ y ∈ (T.sigma fun m ↦ m.primeFactors).image w458993, w176423 M y := by
        rw [sum_image]
        rintro ⟨m, p⟩ hx ⟨m', p'⟩ hy h
        have hp := (mem_sigma.mp (mem_coe.mp hx)).2
        have hp' := (mem_sigma.mp (mem_coe.mp hy)).2
        simp only [w458993, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have hmm : m = m' := by
          calc m = p ^ m.factorization p * (m / p ^ m.factorization p) :=
                (Nat.ordProj_mul_ordCompl_eq_self m p).symm
            _ = p' ^ m'.factorization p' * (m' / p' ^ m'.factorization p') := by rw [h1, h2]
            _ = m' := Nat.ordProj_mul_ordCompl_eq_self m' p'
        have hpp : p = p' := by
          calc p = (p ^ m.factorization p).minFac :=
                ((Nat.prime_of_mem_primeFactors hp).pow_minFac (w573381 hp)).symm
            _ = (p' ^ m'.factorization p').minFac := by rw [h2]
            _ = p' := (Nat.prime_of_mem_primeFactors hp').pow_minFac (w573381 hp')
        subst hmm hpp
        rfl
    _ ≤ ∑ y ∈ U ×ˢ Ioc 0 M, w176423 M y := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ ↦ hnn y
        intro y hy
        obtain ⟨⟨m, p⟩, hx, rfl⟩ := mem_image.mp hy
        obtain ⟨hm, hp⟩ := mem_sigma.mp hx
        have hp' := Nat.prime_of_mem_primeFactors hp
        simp only [w458993, mem_product, mem_Ioc]
        refine ⟨hU m hm p hp' (Nat.dvd_of_mem_primeFactors hp), pow_pos hp'.pos _, ?_⟩
        exact (Nat.le_of_dvd (hT m hm).1 (Nat.ordProj_dvd m p)).trans (hT m hm).2
    _ = ∑ n ∈ U, ∑ k ∈ Ioc 0 M, w176423 M (n, k) := sum_product _ _ _
    _ ≤ ∑ n ∈ U, w782997 ((M : ℝ) / n) := by
        refine sum_le_sum fun n hn ↦ ?_
        have w143865 := w416294 n hn
        rw [w782997, Nat.floor_div_natCast, Nat.floor_natCast]
        simp only [w176423]
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ Real.log_natCast_nonneg k
        simp only [mem_filter, mem_Ioc] at hk ⊢
        refine ⟨⟨hk.1.1, (Nat.le_div_iff_mul_le w143865).mpr ?_⟩, hk.2.1⟩
        rw [mul_comm]
        exact hk.2.2

theorem v728609 (T : Finset ℕ) {Y B : ℝ} (hY : 2 ≤ Y) (hT : ∀ m ∈ T, 0 < m)
    (hB : ∑ m ∈ T, log m ≤ B) : (T.card : ℝ) ≤ √Y + 2 * B / log Y := by
  classical
  have hL : 0 < log Y := log_pos (by linarith)
  rw [← card_filter_add_card_filter_not (fun m : ℕ ↦ (m : ℝ) ≤ √Y)]
  push_cast
  refine add_le_add ?_ ?_
  · calc ((T.filter fun m : ℕ ↦ (m : ℝ) ≤ √Y).card : ℝ) ≤ (Icc 1 ⌊√Y⌋₊).card := by
          refine Nat.cast_le.mpr (card_le_card fun m hm ↦ ?_)
          obtain ⟨hm, hle⟩ := mem_filter.mp hm
          exact mem_Icc.mpr ⟨hT m hm, Nat.le_floor hle⟩
      _ ≤ √Y := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]
          exact Nat.floor_le (sqrt_nonneg _)
  · calc ((T.filter fun m : ℕ ↦ ¬ (m : ℝ) ≤ √Y).card : ℝ)
          = ∑ m ∈ T.filter (fun m : ℕ ↦ ¬ (m : ℝ) ≤ √Y), (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ T.filter (fun m : ℕ ↦ ¬ (m : ℝ) ≤ √Y), 2 * log m / log Y := by
          refine sum_le_sum fun m hm ↦ ?_
          have hlt : √Y < m := not_le.mp (mem_filter.mp hm).2
          rw [le_div_iff₀ hL, one_mul]
          have h := log_lt_log (sqrt_pos.mpr (by linarith)) hlt
          rw [log_sqrt (by linarith)] at h
          linarith
      _ ≤ ∑ m ∈ T, 2 * log m / log Y :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ ↦
            div_nonneg (mul_nonneg zero_le_two (Real.log_natCast_nonneg m)) hL.le
      _ = 2 * (∑ m ∈ T, log m) / log Y := by rw [← sum_div, ← mul_sum]
      _ ≤ 2 * B / log Y := by gcongr

end w301029

open Finset Real w301029 in
theorem w007950 : w191495 := by
  classical
  intro hS q χ hq hχ
  obtain ⟨C₁, hC₁⟩ := hS q χ hq hχ
  obtain ⟨C₂, hC₂, w560215⟩ : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : ℝ, 0 ≤ x → w782997 x ≤ C₂ * x :=
    ⟨_, add_nonneg (log_nonneg (by norm_num)) (div_nonneg (by norm_num) (log_nonneg one_le_two)),
      fun x hx ↦ w365989 hx⟩
  refine ⟨1 + 2 * C₁ * C₂, fun Y hY T hT ↦ ?_⟩
  have w597482 : 0 < Y := by linarith
  have hL : 0 < log Y := log_pos (by linarith)
  have hU : ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (w566262 χ), (1 / n : ℝ) ≤ C₁ * √(log Y) := by
    refine hC₁ Y hY _ fun n hn ↦ ?_
    obtain ⟨hn, hN⟩ := mem_filter.mp hn
    exact ⟨hN, (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le w597482.le)⟩
  have w463900 : ∑ m ∈ T, log m ≤ C₂ * Y * (C₁ * √(log Y)) := by
    calc ∑ m ∈ T, log m
        ≤ ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (w566262 χ), w782997 ((⌊Y⌋₊ : ℝ) / n) := by
          refine w959417 T _ ⌊Y⌋₊ (fun m hm ↦ ⟨(hT m hm).1.1, Nat.le_floor (hT m hm).2⟩)
            (fun m hm p hp _ ↦ ?_) fun n hn ↦ (mem_Icc.mp (mem_filter.mp hn).1).1
          have h := w524278 (hT m hm).1 hp
          exact mem_filter.mpr
            ⟨mem_Icc.mpr ⟨h.1, (Nat.div_le_self _ _).trans (Nat.le_floor (hT m hm).2)⟩, h⟩
      _ ≤ ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (w566262 χ), C₂ * Y * (1 / n : ℝ) := by
          refine sum_le_sum fun n hn ↦ ?_
          have w143865 : (0 : ℝ) < n := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hn).1).1
          calc w782997 ((⌊Y⌋₊ : ℝ) / n) ≤ C₂ * ((⌊Y⌋₊ : ℝ) / n) :=
                w560215 _ (by positivity)
            _ ≤ C₂ * (Y / n) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.floor_le w597482.le)
                  w143865.le) hC₂
            _ = C₂ * Y * (1 / n) := by ring
      _ = C₂ * Y * ∑ n ∈ (Icc 1 ⌊Y⌋₊).filter (w566262 χ), (1 / n : ℝ) := by rw [mul_sum]
      _ ≤ C₂ * Y * (C₁ * √(log Y)) := mul_le_mul_of_nonneg_left hU (mul_nonneg hC₂ w597482.le)
  have hcard := v728609 T hY (fun m hm ↦ (hT m hm).1.1) w463900
  have h1 : √Y ≤ Y / √(log Y) := by
    rw [le_div_iff₀ (sqrt_pos.mpr hL), ← sqrt_mul w597482.le]
    calc √(Y * log Y) ≤ √(Y * Y) := by
          gcongr
          linarith [log_le_sub_one_of_pos w597482]
      _ = Y := sqrt_mul_self w597482.le
  have h2 : 2 * (C₂ * Y * (C₁ * √(log Y))) / log Y = 2 * C₁ * C₂ * (Y / √(log Y)) := by
    have hsq : √(log Y) * √(log Y) = log Y := mul_self_sqrt hL.le
    have hs : √(log Y) ≠ 0 := (sqrt_pos.mpr hL).ne'
    calc 2 * (C₂ * Y * (C₁ * √(log Y))) / log Y
        = 2 * (C₂ * Y * (C₁ * √(log Y))) / (√(log Y) * √(log Y)) := by rw [hsq]
      _ = 2 * C₁ * C₂ * (Y / √(log Y)) := by field_simp
  calc (T.card : ℝ) ≤ √Y + 2 * (C₂ * Y * (C₁ * √(log Y))) / log Y := hcard
    _ ≤ Y / √(log Y) + 2 * C₁ * C₂ * (Y / √(log Y)) := by rw [h2]; linarith
    _ = (1 + 2 * C₁ * C₂) * Y / √(log Y) := by ring

end w439130.v648205.w626428
