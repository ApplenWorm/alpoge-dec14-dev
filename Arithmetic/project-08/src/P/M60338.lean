module
public import P.M22568

@[expose] public section

namespace w387988

open PeriodPair

private noncomputable def w739963 (L : PeriodPair) (n : ℕ) : ℂ :=
  (2 * (n : ℂ) - 1) * L.G (2 * n)

private lemma w296439 (hrec : w390926) {L : PeriodPair} {c₄ c₆ : ℂ}
    {u : ℝ} (hu : 0 ≤ u) (h₂ : L.g₂ = c₄ / 12) (h₃ : L.g₃ = c₆ / 216) (h₄ : ‖c₄‖ ≤ u ^ 4)
    (h₆ : ‖c₆‖ ≤ u ^ 6) (n : ℕ) (hn : 2 ≤ n) : ‖w739963 L n‖ ≤ u ^ (2 * n) / 200 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | w520164
  · have h : w739963 L 2 = c₄ / 240 := by
      rw [g₂] at h₂
      simp only [w739963]
      norm_num
      linear_combination h₂ / 20
    rw [h, norm_div]
    norm_num
    linarith [pow_nonneg hu 4]
  · have h : w739963 L 3 = c₆ / 6048 := by
      rw [g₃] at h₃
      simp only [w739963]
      norm_num
      linear_combination h₃ / 28
    rw [h, norm_div]
    norm_num
    linarith [pow_nonneg hu 6]
  · have hr : (2 * (n : ℂ) + 1) * ((n : ℂ) - 3) * w739963 L n =
        3 * ∑ m ∈ Finset.Icc 2 (n - 2), w739963 L m * w739963 L (n - m) :=
      hrec L n w520164
    have hsum : ‖∑ m ∈ Finset.Icc 2 (n - 2), w739963 L m * w739963 L (n - m)‖ ≤
        ((n : ℝ) - 3) * (u ^ (2 * n) / 200 / 200) := by
      calc _ ≤ ∑ m ∈ Finset.Icc 2 (n - 2), ‖w739963 L m * w739963 L (n - m)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.Icc 2 (n - 2), u ^ (2 * n) / 200 / 200 := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          rw [norm_mul]
          have h1 := ih m (by omega) hm.1
          have h2 := ih (n - m) (by omega) (by omega)
          have hmn : 2 * n = 2 * m + 2 * (n - m) := by omega
          calc ‖w739963 L m‖ * ‖w739963 L (n - m)‖
              ≤ (u ^ (2 * m) / 200) * (u ^ (2 * (n - m)) / 200) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = u ^ (2 * n) / 200 / 200 := by rw [hmn, pow_add]; ring
        _ = _ := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            show n - 2 + 1 - 2 = n - 3 by omega, Nat.cast_sub (by omega)]
          norm_num
    have hc : (2 * (n : ℂ) + 1) * ((n : ℂ) - 3) = (((2 * n + 1) * (n - 3) : ℝ) : ℂ) := by
      push_cast
      ring
    have hn3 : (1 : ℝ) ≤ (n : ℝ) - 3 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast w520164
      linarith
    rw [hc] at hr
    have hnorm := congrArg norm hr
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm
    norm_num at hnorm
    set X := ‖w739963 L n‖
    set U := u ^ (2 * n)
    have hX : 0 ≤ X := norm_nonneg _
    have hU : 0 ≤ U := by positivity
    have h1 : ((n : ℝ) - 3) * ((2 * n + 1) * X - 3 * U / 40000) ≤ 0 := by nlinarith
    have h2 : (2 * n + 1) * X - 3 * U / 40000 ≤ 0 := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith
    have h3 : X ≤ (2 * n + 1) * X := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    linarith

private lemma w314463 (L : PeriodPair) (i : ℕ) :
    (L.weierstrassPExceptSeries 0 0).coeff i = if i = 0 then 0 else (i + 1) * L.G (i + 2) := by
  simp [weierstrassPExceptSeries, FormalMultilinearSeries.coeff_ofScalars]

private lemma w016108 (hrec : w390926) {L : PeriodPair} {c₄ c₆ : ℂ}
    {u : ℝ} (hu : 0 ≤ u) (h₂ : L.g₂ = c₄ / 12) (h₃ : L.g₃ = c₆ / 216) (h₄ : ‖c₄‖ ≤ u ^ 4)
    (h₆ : ‖c₆‖ ≤ u ^ 6) (i : ℕ) :
    ‖(L.weierstrassPExceptSeries 0 0).coeff i‖ ≤ u ^ 2 / 200 * u ^ i := by
  rw [w314463]
  split_ifs with hi
  · simp only [norm_zero]
    positivity
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | hodd
  · have hk : 1 ≤ k := by omega
    have h : ((k + k : ℕ) + 1 : ℂ) * L.G (k + k + 2) = w739963 L (k + 1) := by
      simp only [w739963]
      rw [show 2 * (k + 1) = k + k + 2 by ring]
      push_cast
      ring
    rw [h]
    calc ‖w739963 L (k     + 1)‖ ≤ u ^ (2 * (k + 1)) / 200 :=
          w296439          hrec hu h₂ h₃ h₄ h₆ (k + 1) (by omega)
      _ = u ^ 2 / 200 * u ^ (k + k) := by
          rw [show 2 * (k + 1) = 2 + (k + k) by ring, pow_add]
          ring
  · rw [L.G_eq_zero_of_odd (i + 2) (by simpa [Nat.odd_add] using hodd), mul_zero, norm_zero]
    positivity

private lemma w236047 (hrec : w390926) {L : PeriodPair}
    {c₄ c₆ : ℂ} {u : ℝ} (hu : 0 ≤ u) (h₂ : L.g₂ = c₄ / 12) (h₃ : L.g₃ = c₆ / 216)
    (h₄ : ‖c₄‖ ≤ u ^ 4) (h₆ : ‖c₆‖ ≤ u ^ 6) {r : ℝ} (w860678 : u * r < 1)
    (hr : ∀ l ∈ L.lattice, l ≠ 0 → r ≤ ‖l‖) {z : ℂ} (hz : ‖z‖ < r) :
    ‖L.weierstrassPExcept 0 z‖ ≤ u ^ 2 / 200 * (1 - u * r)⁻¹ := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hz.le
  have hs := L.weierstrassPExceptSeries_hasSum 0 z 0 fun l hl => by
    simpa using hz.trans_le (hr l l.2 hl)
  refine hs.norm_le_of_bounded
    ((hasSum_geometric_of_lt_one (mul_nonneg hu hr0) w860678).mul_left (u ^ 2 / 200)) fun i => ?_
  rw [sub_zero, norm_mul, norm_pow, mul_pow]
  calc ‖(L.weierstrassPExceptSeries 0 0).coeff i‖ * ‖z‖ ^ i ≤ (u ^ 2 / 200 * u ^ i) * r ^ i :=
        mul_le_mul (w016108 hrec hu h₂ h₃ h₄ h₆ i)
          (pow_le_pow_left₀ (norm_nonneg _) hz.le i) (by positivity) (by positivity)
    _ = u ^ 2 / 200 * (u ^ i * r ^ i) := by ring

private lemma w871911 (L : PeriodPair) {w644953 : ℂ} (h₀ : w644953 ∈ L.lattice)
    (h₀' : w644953 ≠ 0) :
    ∃ ω ∈ L.lattice, ω ≠ 0 ∧ ‖ω‖ ≤ ‖w644953‖ ∧ ∀ l ∈ L.lattice, l ≠ 0 → ‖ω‖ ≤ ‖l‖ := by
  have : DiscreteTopology (L.lattice : Set ℂ) := inferInstanceAs (DiscreteTopology L.lattice)
  have hfin : (Metric.closedBall (0 : ℂ) ‖w644953‖ ∩ (L.lattice : Set ℂ)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall L.isClosed_lattice
  obtain ⟨ω, ⟨⟨w453259, w049410⟩, w038838⟩, w159613⟩ :=
    Set.exists_min_image ((Metric.closedBall (0 : ℂ) ‖w644953‖ ∩ (L.lattice : Set ℂ)) \ {0})
      (‖·‖) (hfin.subset Set.sdiff_subset) ⟨w644953, ⟨by simp, h₀⟩, h₀'⟩
  have w113766 : ‖ω‖ ≤ ‖w644953‖ := by simpa using w453259
  refine ⟨ω, w049410, w038838, w113766, fun l hl w308160 => ?_⟩
  by_cases hle : ‖l‖ ≤ ‖w644953‖
  · exact w159613 l ⟨⟨by simpa using hle, hl⟩, w308160⟩
  · exact w113766.trans (le_of_not_ge hle)

theorem w275845 : w236090 := by
  intro hrec W L hL w644953 w829183 w716002
  obtain ⟨h₂, h₃⟩ := hL
  have hS0 : 0 ≤ w019674 W := le_max_of_le_left (by positivity)
  rcases hS0.eq_or_lt with hS | w871604
  · rw [← hS, Real.zero_rpow (by norm_num)]
    exact norm_nonneg _
  by_contra hlt
  rw [not_le] at hlt
  set S := w019674 W
  set u := S ^ (1 / 12 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos w871604 _
  have w938489 : u ^ 12 = S := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w871604.le]
    norm_num
  have h₄ : ‖W.c₄‖ ≤ u ^ 4 := by
    have h : ‖W.c₄‖ ^ 3 ≤ (u ^ 4) ^ 3 := by
      rw [← pow_mul]
      norm_num
      rw [w938489]
      exact le_max_left _ _
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h
  have h₆ : ‖W.c₆‖ ≤ u ^ 6 := by
    have h : ‖W.c₆‖ ^ 2 ≤ (u ^ 6) ^ 2 := by
      rw [← pow_mul]
      norm_num
      rw [w938489]
      exact le_max_right _ _
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h
  obtain ⟨ω, w049410, w038838, w297228, w116756⟩ := w871911 L w829183 w716002
  set a := ‖ω‖
  have ha0 : 0 < a := norm_pos_iff.mpr w038838
  have hneg : S ^ (-(1 / 12 : ℝ)) = u⁻¹ := Real.rpow_neg w871604.le _
  have hua : u * a < 1 := by
    have h1 : a < u⁻¹ := hneg ▸ w297228.trans_lt hlt
    calc u * a < u * u⁻¹ := mul_lt_mul_of_pos_left h1 hu0
      _ = 1 := mul_inv_cancel₀ hu0.ne'
  set M := u ^ 2 / 200 * (1 - u * a)⁻¹
  have w646646 : 0 ≤ M := mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith))
  have w700477 : ∀ z : ℂ, ‖z‖ < a → ‖L.weierstrassPExcept 0 z‖ ≤ M := fun z hz =>
    w236047 hrec hu0.le h₂ h₃ h₄ h₆ hua w116756 hz
  set K := 2 * M * a ^ 2 + 4 with hK
  have w156710 : 4 ≤ K := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) w646646) (sq_nonneg a)
    linarith
  set s : ℝ := (K + 1)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.mpr (by linarith)
  have hs1 : s ≤ 1 / 2 := by
    rw [hs, inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  set z₁ : ℂ := ((1 - s : ℝ) : ℂ) * ω with hz₁
  set z₂ : ℂ := ((-s : ℝ) : ℂ) * ω with hz₂
  have hn₁ : ‖z₁‖ = (1 - s) * a := by
    rw [hz₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hn₂ : ‖z₂‖ = s * a := by
    rw [hz₂, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hs0]
  have hsub : z₁ - ω = z₂ := by
    rw [hz₁, hz₂]
    push_cast
    ring
  have e₁ : L.weierstrassPExcept 0 z₁ + 1 / z₁ ^ 2 = L.weierstrassP z₁ := by
    simpa using L.weierstrassPExcept_add 0 z₁
  have e₂ : L.weierstrassPExcept 0 z₂ + 1 / z₂ ^ 2 = L.weierstrassP z₂ := by
    simpa using L.weierstrassPExcept_add 0 z₂
  have w128896 : L.weierstrassP z₂ = L.weierstrassP z₁ := by
    rw [← hsub]
    exact L.weierstrassP_sub_coe z₁ ⟨ω, w049410⟩
  have key : 1 / z₂ ^ 2 =
      L.weierstrassPExcept 0 z₁ - L.weierstrassPExcept 0 z₂ + 1 / z₁ ^ 2 := by
    linear_combination e₂ - e₁ + w128896
  have hA : 1 / (s * a) ^ 2 ≤ 2 * M + 1 / ((1 - s) * a) ^ 2 := by
    have hnorm := congrArg norm key
    rw [norm_div, norm_one, norm_pow, hn₂] at hnorm
    rw [hnorm]
    calc ‖L.weierstrassPExcept 0 z₁ - L.weierstrassPExcept 0 z₂ + 1 / z₁ ^ 2‖
        ≤ ‖L.weierstrassPExcept 0 z₁‖ + ‖L.weierstrassPExcept 0 z₂‖ + ‖1 / z₁ ^ 2‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ M + M + 1 / ((1 - s) * a) ^ 2 := by
          rw [norm_div, norm_one, norm_pow, hn₁]
          have b₁ := w700477 z₁ (by rw [hn₁, sub_mul, one_mul]; linarith [mul_pos hs0 ha0])
          have b₂ := w700477 z₂ (by
            rw [hn₂]
            have := mul_le_mul_of_nonneg_right hs1 ha0.le
            linarith)
          linarith
      _ = 2 * M + 1 / ((1 - s) * a) ^ 2 := by ring
  have hB : 1 / ((1 - s) * a) ^ 2 ≤ 4 / a ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos (mul_pos (by linarith) ha0) 2) (by positivity)]
    have h12 : (1 / 2 : ℝ) ≤ 1 - s := by linarith
    have w428469 : (1 / 4 : ℝ) ≤ (1 - s) ^ 2 := by
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ (1 - s) ^ 2 := pow_le_pow_left₀ (by norm_num) h12 2
    calc 1 * a ^ 2 = 4 * (1 / 4) * a ^ 2 := by ring
      _ ≤ 4 * (1 - s) ^ 2 * a ^ 2 := by gcongr
      _ = 4 * ((1 - s) * a) ^ 2 := by ring
  have hC : 1 / (s * a) ^ 2 = (K + 1) ^ 2 / a ^ 2 := by
    have hK1 : K + 1 ≠ 0 := by linarith
    rw [hs]
    field_simp
  have h5 : (K + 1) ^ 2 / a ^ 2 ≤ 2 * M + 4 / a ^ 2 := by linarith
  have w911673 := mul_le_mul_of_nonneg_left h5 (sq_nonneg a)
  have e₃ : a ^ 2 * ((K + 1) ^ 2 / a ^ 2) = (K + 1) ^ 2 := by field_simp
  have e₄ : a ^ 2 * (2 * M + 4 / a ^ 2) = K := by
    rw [hK]
    field_simp
  have h7 : (K + 1) ^ 2 ≤ K := by
    calc (K + 1) ^ 2 = a ^ 2 * ((K + 1) ^ 2 / a ^ 2) := e₃.symm
      _ ≤ a ^ 2 * (2 * M + 4 / a ^ 2) := w911673
      _ = K := e₄
  linarith [sq_nonneg K, show (K + 1) ^ 2 = K ^ 2 + 2 * K + 1 by ring]

end w387988
