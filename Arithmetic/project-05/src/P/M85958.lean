module
public import P.M82168

@[expose] public section

namespace w387988.w902596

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

private lemma w367420 {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (m + 1) ^ k ≤ k ^ k * 2 ^ m := by
  have hm : m + 1 ≤ k * (m / k + 1) := Nat.lt_mul_div_succ m (by omega)
  have hq : m / k + 1 ≤ 2 ^ (m / k) := Nat.lt_two_pow_self
  calc (m + 1) ^ k ≤ (k * 2 ^ (m / k)) ^ k :=
        Nat.pow_le_pow_left (hm.trans (Nat.mul_le_mul_left _ hq)) _
    _ = k ^ k * 2 ^ (m / k * k) := by rw [mul_pow, ← pow_mul]
    _ ≤ k ^ k * 2 ^ m :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self m k))

private lemma w562179 {K : ℕ} (hK : w919875 (1 / (((1 : ℕ) : ℝ) + 1)) K)
    {a n : ℕ} (ha : 2 ≤ a) (hn : 10 + 4 * Nat.log 2 K ≤ n) : a ^ n ≤ w856042 (a ^ n - 1) ^ 2 := by
  set R := w856042 (a ^ n - 1)
  have w462571 : 1 ≤ a ^ n := Nat.one_le_pow _ _ (by omega)
  have hcast : (a : ℤ) ^ n + -1 = ((a ^ n - 1 : ℕ) : ℤ) := by push_cast [w462571]; ring
  have w713276 : (a : ℤ) ^ n + -1 ≠ 0 := by
    have : (a : ℤ) ≤ (a : ℤ) ^ n := le_self_pow₀ (by omega) (by omega)
    omega
  have w688553 : ((a : ℝ) ^ n) ^ 4 ≤ (K : ℝ) ^ 4 * ((a : ℝ) * R) ^ 6 := by
    have h := hK a (-1) n ha (by norm_num) w713276
    simp only [w325333, hcast, Int.natAbs_natCast, Int.cast_neg, Int.cast_one, abs_neg, abs_one,
      mul_one] at h
    calc ((a : ℝ) ^ n) ^ 4 ≤ ((K : ℝ) * ((a : ℝ) * R) ^ (1 + 1 / (((1 : ℕ) : ℝ) + 1))) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h 4
      _ = (K : ℝ) ^ 4 * ((a : ℝ) * R) ^ 6 := by
          rw [mul_pow]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  have w083233 : (a ^ n) ^ 4 ≤ K ^ 4 * (a * R) ^ 6 := by exact_mod_cast w688553
  have w156710 : K ^ 4 * a ^ 6 ≤ a ^ n :=
    calc K ^ 4 * a ^ 6 ≤ (a ^ (Nat.log 2 K + 1)) ^ 4 * a ^ 6 := by
          gcongr
          exact (Nat.lt_pow_succ_log_self one_lt_two K).le.trans (Nat.pow_le_pow_left ha _)
      _ = a ^ (4 * Nat.log 2 K + 10) := by ring
      _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : a ^ n * (a ^ n) ^ 3 ≤ a ^ n * (R ^ 2) ^ 3 :=
    calc a ^ n * (a ^ n) ^ 3 = (a ^ n) ^ 4 := by ring
      _ ≤ K ^ 4 * a ^ 6 * R ^ 6 := by rw [mul_pow] at w083233; linarith
      _ ≤ a ^ n * R ^ 6 := Nat.mul_le_mul_right _ w156710
      _ = a ^ n * (R ^ 2) ^ 3 := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 (Nat.le_of_mul_le_mul_left h3 (by omega))

theorem w143164 : w131677 := by
  intro hτ K hK a j n ha hn
  unfold w198190 at hn
  set k := 6 * (j + 1) with hk
  clear_value k
  set m := Nat.log 2 n
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  by_contra w373821
  push Not at w373821
  set e : ℝ := 2 - 1 / ((j : ℝ) + 1) with he
  have hj0 : 0 < 1 / ((j : ℝ) + 1) := by positivity
  have hj : 1 / ((j : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  set Y := ⌊(n : ℝ) ^ e⌋₊
  have w651264 : (Y : ℝ) ≤ (n : ℝ) ^ e := Nat.floor_le (by positivity)
  have w722820 : 1 ≤ Y := Nat.le_floor (by simpa using Real.one_le_rpow hnR (by linarith))
  have w515559 : Y ≤ n ^ 2 := by
    have : (Y : ℝ) ≤ (n : ℝ) ^ 2 := by
      refine w651264.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hnR (by push_cast; linarith)
    exact_mod_cast this
  have hR := w744248 ha hn1 w722820 fun p hp hpd => Nat.le_floor (w373821 p hp hpd).le
  set s := Y.sqrt
  set t := n.divisors.card
  have w956776 : a * Y ≤ a ^ (2 * m + 3) :=
    calc a * Y ≤ a * (2 ^ (m + 1)) ^ 2 :=
          Nat.mul_le_mul_left _ (w515559.trans (Nat.pow_le_pow_left
            (Nat.lt_pow_succ_log_self one_lt_two n).le 2))
      _ ≤ a * (a ^ (m + 1)) ^ 2 := by gcongr
      _ = a ^ (2 * m + 3) := by ring
  have hb : n ≤ 2 * (2 * m + 3) * s * t := by
    refine (Nat.pow_le_pow_iff_right (a := a) (by omega)).1 ?_
    calc a ^ n ≤ w856042 (a ^ n - 1) ^ 2 := w562179 hK ha (by omega)
      _ ≤ ((a ^ (2 * m + 3)) ^ (s * t)) ^ 2 :=
          Nat.pow_le_pow_left (hR.trans (Nat.pow_le_pow_left w956776 _)) 2
      _ = a ^ (2 * (2 * m + 3) * s * t) := by rw [← pow_mul, ← pow_mul]; ring_nf
  have w574596 : Y ^ (j + 1) * n ≤ n ^ (2 * (j + 1)) := by
    have : (Y : ℝ) ^ (j + 1) ≤ (n : ℝ) ^ (2 * j + 1) :=
      calc (Y : ℝ) ^ (j + 1) ≤ ((n : ℝ) ^ e) ^ (j + 1) := by gcongr
        _ = (n : ℝ) ^ (2 * j + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
          congr 1
          rw [he]
          field_simp
          push_cast
          ring
    have : Y ^ (j + 1) ≤ n ^ (2 * j + 1) := by exact_mod_cast this
    calc Y ^ (j + 1) * n ≤ n ^ (2 * j + 1) * n := Nat.mul_le_mul_right _ this
      _ = n ^ (2 * (j + 1)) := by ring
  have hc : s ^ k * n ^ 3 ≤ n ^ k :=
    calc s ^ k * n ^ 3 = ((s ^ 2) ^ (j + 1) * n) ^ 3 := by rw [hk]; ring
      _ ≤ (Y ^ (j + 1) * n) ^ 3 := by gcongr; exact Nat.sqrt_le' Y
      _ ≤ (n ^ (2 * (j + 1))) ^ 3 := Nat.pow_le_pow_left w574596 3
      _ = n ^ k := by rw [hk]; ring
  have hd : (2 * m + 3) ^ k ≤ (3 * k) ^ k * n :=
    calc (2 * m + 3) ^ k ≤ (3 * (m + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
      _ = 3 ^ k * (m + 1) ^ k := mul_pow _ _ _
      _ ≤ 3 ^ k * (k ^ k * 2 ^ m) :=
          Nat.mul_le_mul_left _ (w367420 (by omega) m)
      _ ≤ 3 ^ k * (k ^ k * n) := by gcongr; exact Nat.pow_log_le_self 2 (by omega)
      _ = (3 * k) ^ k * n := by rw [mul_pow]; ring
  have ht := hτ k n (by omega) hn1
  generalize 2 ^ k = E at ht hn
  have hfin : n * (n ^ k * n ^ 2) ≤ (6 * k ^ (E + 1)) ^ k * (n ^ k * n ^ 2) :=
    calc n * (n ^ k * n ^ 2) = n ^ k * n ^ 3 := by ring
      _ ≤ (2 * (2 * m + 3) * s * t) ^ k * n ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb k)
      _ = 2 ^ k * (2 * m + 3) ^ k * (s ^ k * n ^ 3) * t ^ k := by
          rw [mul_pow, mul_pow, mul_pow]; ring
      _ ≤ 2 ^ k * ((3 * k) ^ k * n) * n ^ k * (k ^ (k * E) * n) := by gcongr
      _ = (6 * k ^ (E + 1)) ^ k * (n ^ k * n ^ 2) := by
          rw [mul_pow 6, ← pow_mul, show (6 : ℕ) = 2 * 3 from rfl, mul_pow 2, mul_pow 3]
          ring
  have hle := Nat.le_of_mul_le_mul_right hfin (by positivity)
  have w470346 : (6 * k ^ (E + 1)) ^ k ≤ (8 * k ^ (E + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
  omega

end w387988.w902596
