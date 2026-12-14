module
public import P.M29757

@[expose] public section

namespace w387988

open w351061 Finset

private lemma w259683 {a n p : ℕ} (hp : p.Prime) (hn : 0 < n) (ha : 1 ≤ a)
    (h : p ∣ a ^ n - 1) : ∃ d, 0 < d ∧ d ∣ n ∧ d ∣ p - 1 ∧ p ∣ a ^ d - 1 := by
  have := Fact.mk hp
  have cast_eq_one {m : ℕ} : ((a : ZMod p) ^ m = 1) ↔ p ∣ a ^ m - 1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha), Nat.ModEq.comm,
      ← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  have h1 := cast_eq_one.2 h
  have hdn : orderOf (a : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one h1
  refine ⟨_, Nat.pos_of_dvd_of_pos hdn hn, hdn, ZMod.orderOf_dvd_card_sub_one ?_,
    cast_eq_one.1 (pow_orderOf_eq_one _)⟩
  rintro h0
  rw [h0, zero_pow hn.ne'] at h1
  exact zero_ne_one h1

private lemma w744248 {a n Y : ℕ} (ha : 2 ≤ a) (hn : 0 < n) (hY : 1 ≤ Y)
    (h : ∀ p : ℕ, p.Prime → p ∣ a ^ n - 1 → p ≤ Y) :
    w856042 (a ^ n - 1) ≤ (a * Y) ^ (Y.sqrt * n.divisors.card) := by
  classical
  set s := Y.sqrt
  set τ := n.divisors.card
  have w462571 {d : ℕ} (hd : 0 < d) : 0 < a ^ d - 1 := by
    have := Nat.pow_le_pow_left ha d
    have := Nat.one_lt_two_pow hd.ne'
    omega
  set small := fun p => ∃ d ∈ n.divisors, d ≤ s ∧ p ∣ a ^ d - 1
  have w740289 : ∏ p ∈ (a ^ n - 1).primeFactors with small p, p ≤ a ^ (s * τ) := by
    have w728137 : ∏ p ∈ (a ^ n - 1).primeFactors with small p, p ∣
        ∏ d ∈ n.divisors with d ≤ s, (a ^ d - 1) := by
      refine Finset.prod_primes_dvd _ (fun p hp => ?_) fun p hp => ?_
      · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).prime
      · obtain ⟨d, hd, hds, hpd⟩ := (Finset.mem_filter.1 hp).2
        exact hpd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hd, hds⟩))
    refine (Nat.le_of_dvd (Finset.prod_pos fun d hd => w462571 ?_) w728137).trans ?_
    · exact Nat.pos_of_mem_divisors (Finset.mem_filter.1 hd).1
    calc ∏ d ∈ n.divisors with d ≤ s, (a ^ d - 1)
        ≤ (a ^ s) ^ #{d ∈ n.divisors | d ≤ s} := Finset.prod_le_pow_card _ _ _ fun d hd =>
          (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (Finset.mem_filter.1 hd).2)
      _ ≤ (a ^ s) ^ τ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega))
          (Finset.card_filter_le _ _)
      _ = a ^ (s * τ) := (pow_mul _ _ _).symm
  have w657095 : ∏ p ∈ (a ^ n - 1).primeFactors with ¬ small p, p ≤ Y ^ (s * τ) := by
    set w865349 := {p ∈ (a ^ n - 1).primeFactors | ¬ small p}
    have hsub : w865349.image (fun p : ℕ => p - 1) ⊆
        (n.divisors.filter (s < ·)).biUnion fun d => {k ∈ Ioc 0 Y | d ∣ k} := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨hpf, hps⟩ := Finset.mem_filter.1 hp
      have hpp := Nat.prime_of_mem_primeFactors hpf
      have hpd := Nat.dvd_of_mem_primeFactors hpf
      obtain ⟨d, w579870, hdn, w350140, w279919⟩ := w259683 hpp hn (by omega) hpd
      have w157548 : d ∈ n.divisors := Nat.mem_divisors.2 ⟨hdn, hn.ne'⟩
      have w361782 : s < d := lt_of_not_ge fun hds => hps ⟨d, w157548, hds, w279919⟩
      have := hpp.two_le
      have := h p hpp hpd
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨d, ⟨w157548, w361782⟩, ⟨by omega, by omega⟩, w350140⟩
    have hinj : Set.InjOn (fun p : ℕ => p - 1) w865349 := fun p hp q hq hpq => by
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).two_le
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hq).1).two_le
      simp only at hpq
      omega
    have hcard : #w865349 ≤ s * τ := by
      rw [← Finset.card_image_of_injOn hinj]
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ s fun d hd => ?_).trans ?_
      · rw [Nat.Ioc_filter_dvd_card_eq_div]
        have hlt : Y / (s + 1) < s + 1 :=
          (Nat.div_lt_iff_lt_mul (Nat.succ_pos s)).2 (Nat.lt_succ_sqrt Y)
        have w157548 : Y / d ≤ Y / (s + 1) :=
          Nat.div_le_div_left (Finset.mem_filter.1 hd).2 (Nat.succ_pos s)
        omega
      · rw [smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)
    calc ∏ p ∈ w865349, p ≤ Y ^ #w865349 := Finset.prod_le_pow_card _ _ _ fun p hp =>
          h p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
            (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
      _ ≤ Y ^ (s * τ) := Nat.pow_le_pow_right hY hcard
  calc w856042 (a ^ n - 1) = (∏ p ∈ (a ^ n - 1).primeFactors with small p, p) *
        ∏ p ∈ (a ^ n - 1).primeFactors with ¬ small p, p :=
        (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ a ^ (s * τ) * Y ^ (s * τ) := Nat.mul_le_mul w740289 w657095
    _ = (a * Y) ^ (s * τ) := (mul_pow _ _ _).symm

private lemma w321693 (hτ : w602980) (w062432 : w323492)
    {a : ℕ} (ha : 2 ≤ a) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ (n : ℝ) ^ (2 - δ) ≤ p := by
  set h := δ / 8 with hh
  have w767044 : 0 < h := by positivity
  obtain ⟨C, hC⟩ := hτ h w767044
  have w819175 : 0 ≤ C := zero_le_one.trans (by simpa using hC 1 le_rfl)
  obtain ⟨c, hc, w621878⟩ := w062432 a ha (-1) (by norm_num) (1 / 2) (by norm_num)
  have ha0 : (0 : ℝ) < a := by positivity
  have w064753 : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
  set K := C * (a : ℝ) ^ h / h
  have hlim : Filter.Tendsto (fun n : ℕ => K * (n : ℝ) ^ (-h) - Real.log c * (n : ℝ)⁻¹)
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_rpow_neg_atTop w767044).comp tendsto_natCast_atTop_atTop
    have h2 := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using (h1.const_mul K).sub (h2.const_mul (Real.log c))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (half_pos w064753)))
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have w143865 : (0 : ℝ) < n := by linarith
  by_contra w373821
  push Not at w373821
  set Y := ⌊(n : ℝ) ^ (2 - δ)⌋₊
  have w651264 : (Y : ℝ) ≤ (n : ℝ) ^ (2 - δ) := Nat.floor_le (by positivity)
  have w722820 : 1 ≤ Y := Nat.le_floor (by simpa using Real.one_le_rpow hnR (by linarith))
  have w305320 := w744248 ha hn1 w722820 fun p hp hpd => Nat.le_floor (w373821 p hp hpd).le
  have w462571 : 1 ≤ a ^ n := Nat.one_le_pow _ _ (by omega)
  have w800715 : c * (a : ℝ) ^ ((n : ℝ) * (1 - 1 / 2)) ≤ w856042 (a ^ n - 1) := by
    have hcast : (a : ℤ) ^ n + -1 = ((a ^ n - 1 : ℕ) : ℤ) := by push_cast [w462571]; ring
    have w713276 : (a : ℤ) ^ n + -1 ≠ 0 := by
      have : (a : ℤ) ≤ (a : ℤ) ^ n := le_self_pow₀ (by omega) (by omega)
      omega
    simpa [w325333, hcast] using w621878 n w713276
  set s : ℕ := Y.sqrt
  set τ : ℕ := n.divisors.card
  have w956776 : (1 : ℝ) ≤ a * Y := by
    have : (1 : ℝ) ≤ Y := by exact_mod_cast w722820
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  have w463900 : Real.log c + n / 2 * Real.log a ≤ s * τ * Real.log (a * Y) := by
    calc Real.log c + n / 2 * Real.log a = Real.log (c * (a : ℝ) ^ ((n : ℝ) * (1 - 1 / 2))) := by
          rw [Real.log_mul hc.ne' (by positivity), Real.log_rpow ha0]; ring
      _ ≤ Real.log (((a * Y) ^ (s * τ) : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (w800715.trans (by exact_mod_cast w305320))
      _ = s * τ * Real.log (a * Y) := by push_cast; rw [Real.log_pow]; push_cast; ring
  have hs : (s : ℝ) ≤ (n : ℝ) ^ (1 - 4 * h) := by
    calc (s : ℝ) ≤ √(Y : ℝ) := Real.nat_sqrt_le_real_sqrt
      _ ≤ √((n : ℝ) ^ (2 - δ)) := Real.sqrt_le_sqrt w651264
      _ = (n : ℝ) ^ (1 - 4 * h) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w143865.le, hh]; congr 1; ring
  have w146394 : Real.log (a * Y) ≤ (a : ℝ) ^ h * (n : ℝ) ^ (2 * h) / h := by
    have w594193 : (Y : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
      w651264.trans (Real.rpow_le_rpow_of_exponent_le hnR (by linarith))
    calc Real.log (a * Y) ≤ (a * Y : ℝ) ^ h / h := Real.log_le_rpow_div (by positivity) w767044
      _ ≤ (a * (n : ℝ) ^ (2 : ℝ)) ^ h / h := by gcongr
      _ = (a : ℝ) ^ h * (n : ℝ) ^ (2 * h) / h := by
          rw [Real.mul_rpow ha0.le (by positivity), ← Real.rpow_mul w143865.le]
  have w974735 : s * τ * Real.log (a * Y) ≤ K * (n : ℝ) ^ (1 - h) := by
    calc (s : ℝ) * τ * Real.log (a * Y)
        ≤ (n : ℝ) ^ (1 - 4 * h) * (C * (n : ℝ) ^ h) * ((a : ℝ) ^ h * (n : ℝ) ^ (2 * h) / h) :=
          mul_le_mul (mul_le_mul hs (hC n hn1) (by positivity) (by positivity)) w146394
            (Real.log_nonneg w956776) (mul_nonneg (by positivity) (mul_nonneg w819175 (by positivity)))
      _ = K * (n : ℝ) ^ (1 - h) := by
          rw [show 1 - h = 1 - 4 * h + h + 2 * h by ring, Real.rpow_add w143865, Real.rpow_add w143865]
          simp only [K]
          field_simp
  have hmul : (K * (n : ℝ) ^ (-h) - Real.log c * (n : ℝ)⁻¹) * n =
      K * (n : ℝ) ^ (1 - h) - Real.log c := by
    rw [show 1 - h = -h + 1 by ring, Real.rpow_add_one w143865.ne', sub_mul, mul_assoc, mul_assoc,
      inv_mul_cancel₀ w143865.ne', mul_one]
  have key := mul_lt_mul_of_pos_right (hn₀ n (le_of_max_le_left hn)) w143865
  rw [hmul] at key
  linarith

theorem w226139 : w072530 := by
  intro hτ w062432 a ha δ hδ
  obtain ⟨n₀, hn₀⟩ :=
    w321693 hτ w062432 ha (lt_min hδ one_pos) (min_le_right δ 1)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  obtain ⟨p, hp, hpd, hle⟩ := hn₀ n (le_of_max_le_left hn)
  refine ⟨p, hp, hpd, le_trans ?_ hle⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_of_max_le_right hn)
    (by linarith [min_le_left δ 1])

end w387988
