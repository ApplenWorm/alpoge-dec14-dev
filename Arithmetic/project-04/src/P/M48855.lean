module
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

private theorem w704772 {m : ℕ} (hm : 0 < m) (a : ℤ) (N : ℕ) (s : Finset ℤ)
    (hs : s ⊆ Finset.Ioc a (a + N)) (hd : ∀ n ∈ s, ∀ n' ∈ s, (m : ℤ) ∣ n - n') :
    (s.card : ℝ) ≤ N / m + 1 := by
  have key : s.card ≤ (N - 1) / m + 1 := by
    have hmaps : Set.MapsTo (fun n : ℤ => (n - a - 1).toNat / m) (s : Set ℤ)
        (Finset.range ((N - 1) / m + 1) : Set ℕ) := by
      intro n hn
      have h1 := Finset.mem_Ioc.mp (hs (Finset.mem_coe.mp hn))
      simp only [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
      exact Nat.div_le_div_right (by omega)
    have hinj : Set.InjOn (fun n : ℤ => (n - a - 1).toNat / m) (s : Set ℤ) := by
      intro n hn n' hn' h
      have w143865 := Finset.mem_coe.mp hn
      have w160907 := Finset.mem_coe.mp hn'
      have h1 := Finset.mem_Ioc.mp (hs w143865)
      have h2 := Finset.mem_Ioc.mp (hs w160907)
      simp only at h
      have hx : (((n - a - 1).toNat : ℕ) : ℤ) = n - a - 1 := Int.toNat_of_nonneg (by omega)
      have hx' : (((n' - a - 1).toNat : ℕ) : ℤ) = n' - a - 1 := Int.toNat_of_nonneg (by omega)
      have w245098 : (n - a - 1).toNat % m = (n' - a - 1).toNat % m := by
        have w049095 : (n - a - 1).toNat ≡ (n' - a - 1).toNat [MOD m] := by
          rw [Nat.modEq_iff_dvd, hx, hx']
          have w672845 := hd n' w160907 n w143865
          convert w672845 using 1
          ring
        exact w049095
      have e1 := Nat.div_add_mod ((n - a - 1).toNat) m
      have e2 := Nat.div_add_mod ((n' - a - 1).toNat) m
      have heq : (n - a - 1).toNat = (n' - a - 1).toNat := by rw [← e1, ← e2, h, w245098]
      omega
    calc s.card ≤ (Finset.range ((N - 1) / m + 1)).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = _ := Finset.card_range _
  calc (s.card : ℝ) ≤ (((N - 1) / m + 1 : ℕ) : ℝ) := by exact_mod_cast key
    _ = (((N - 1) / m : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ ((N - 1 : ℕ) : ℝ) / m + 1 := by gcongr; exact Nat.cast_div_le
    _ ≤ N / m + 1 := by gcongr; exact_mod_cast Nat.sub_le N 1

private theorem w828821 {l e : ℕ} (hl : 2 ≤ l) (he : 1 ≤ e) (K : ℕ) :
    ∑ j ∈ Finset.range K, ((l : ℝ) ^ (j / e + 1))⁻¹ ≤ e / ((l : ℝ) - 1) := by
  have hl' : (1 : ℝ) < l := by exact_mod_cast hl
  have step : ∀ M, ∑ j ∈ Finset.range (e * M), ((l : ℝ) ^ (j / e + 1))⁻¹
      = e * ∑ c ∈ Finset.range M, ((l : ℝ) ^ (c + 1))⁻¹ := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : ∀ i ∈ Finset.range e,
          ((l : ℝ) ^ ((e * M + i) / e + 1))⁻¹ = ((l : ℝ) ^ (M + 1))⁻¹ := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have w281695 : ∑ c ∈ Finset.range K, ((l : ℝ) ^ (c + 1))⁻¹ ≤ 1 / ((l : ℝ) - 1) := by
    have hx0 : (0 : ℝ) ≤ (l : ℝ)⁻¹ := by positivity
    have hx1 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl'
    have w702938 := geom_sum_Ico_le_of_lt_one (m := 1) (n := K + 1) hx0 hx1
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel] at w702938
    have w713276 : (l : ℝ) - 1 ≠ 0 := by linarith
    have w308160 : (l : ℝ) ≠ 0 := by linarith
    calc ∑ c ∈ Finset.range K, ((l : ℝ) ^ (c + 1))⁻¹
        = ∑ c ∈ Finset.range K, (l : ℝ)⁻¹ ^ (1 + c) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [inv_pow, add_comm]
      _ ≤ (l : ℝ)⁻¹ ^ 1 / (1 - (l : ℝ)⁻¹) := w702938
      _ = 1 / ((l : ℝ) - 1) := by
          field_simp
  calc ∑ j ∈ Finset.range K, ((l : ℝ) ^ (j / e + 1))⁻¹
      ≤ ∑ j ∈ Finset.range (e * K), ((l : ℝ) ^ (j / e + 1))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_mul_of_pos_left K he)) (fun j _ _ => by positivity)
    _ = e * ∑ c ∈ Finset.range K, ((l : ℝ) ^ (c + 1))⁻¹ := step K
    _ ≤ e * (1 / ((l : ℝ) - 1)) := by gcongr
    _ = e / ((l : ℝ) - 1) := by ring

theorem w333877 {l e K : ℕ} (hl : 2 ≤ l) (he : 1 ≤ e) (a : ℤ) (N : ℕ) (v : ℤ → ℕ)
    (hK : ∀ n ∈ Finset.Ioc a (a + N), v n ≤ K)
    (w573381 : ∀ j n m, n ∈ Finset.Ioc a (a + N) → m ∈ Finset.Ioc a (a + N) → j ≤ v n → j ≤ v m →
      (l : ℤ) ^ ((j + e - 1) / e) ∣ n - m) :
    ∑ n ∈ Finset.Ioc a (a + N), (v n : ℝ) ≤ e * N / ((l : ℝ) - 1) + K := by
  set I := Finset.Ioc a (a + N) with hI
  have hsum : ∑ n ∈ I, (v n : ℝ) =
      ∑ j ∈ Finset.range K, ((I.filter (fun n => j < v n)).card : ℝ) := by
    have w908846 : ∀ n ∈ I, (v n : ℝ) = ∑ j ∈ Finset.range K, if j < v n then (1 : ℝ) else 0 := by
      intro n hn
      rw [Finset.sum_boole]
      have hf : (Finset.range K).filter (fun j => j < v n) = Finset.range (v n) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        have := hK n hn
        omega
      rw [hf, Finset.card_range]
    rw [Finset.sum_congr rfl w908846, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_boole]
  rw [hsum]
  have hj : ∀ j ∈ Finset.range K,
      ((I.filter (fun n => j < v n)).card : ℝ) ≤ N * ((l : ℝ) ^ (j / e + 1))⁻¹ + 1 := by
    intro j _
    have hm : 0 < l ^ (j / e + 1) := by positivity
    have hc := w704772 hm a N (I.filter (fun n => j < v n)) (Finset.filter_subset _ _) ?_
    · push_cast at hc
      rwa [div_eq_mul_inv] at hc
    · intro n hn n' hn'
      rw [Finset.mem_filter] at hn hn'
      have h := w573381 (j + 1) n n' hn.1 hn'.1 hn.2 hn'.2
      have hce : (j + 1 + e - 1) / e = j / e + 1 := by
        rw [show j + 1 + e - 1 = j + e by omega, Nat.add_div_right _ (by omega)]
      rw [hce] at h
      exact_mod_cast h
  calc ∑ j ∈ Finset.range K, ((I.filter (fun n => j < v n)).card : ℝ)
      ≤ ∑ j ∈ Finset.range K, (N * ((l : ℝ) ^ (j / e + 1))⁻¹ + 1) := Finset.sum_le_sum hj
    _ = N * ∑ j ∈ Finset.range K, ((l : ℝ) ^ (j / e + 1))⁻¹ + K := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp
    _ ≤ N * (e / ((l : ℝ) - 1)) + K := by
      gcongr
      exact w828821 hl he K
    _ = e * N / ((l : ℝ) - 1) + K := by ring
