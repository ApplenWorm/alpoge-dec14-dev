import P.M76620

namespace w823596.w188379

open Polynomial

section
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {a b c : K}

theorem w702315 (hc : c ≠ 0) : v (a * c) < v (b * c) ↔ v a < v b := by
  rw [map_mul, map_mul, mul_lt_mul_iff_left₀ (zero_lt_iff.2 (v.ne_zero_iff.2 hc))]

theorem v908994 (hc : c ≠ 0) : v (a * c) ≤ v (b * c) ↔ v a ≤ v b := by
  rw [← not_lt, w702315 hc, not_lt]

theorem v904578 {a' b' : K} (h : v a ≤ v a') (h' : v b ≤ v b') : v (a * b) ≤ v (a' * b') := by
  rw [map_mul, map_mul]; exact mul_le_mul' h h'

theorem w682903 (h : v a ≤ 1) (b : K) : v (a * b) ≤ v b := by
  rw [map_mul]; exact mul_le_of_le_one_left' h

theorem w718029 (h : v a < 1) (hb : b ≠ 0) : v (a * b) < v b := by
  have := (w702315 (v := v) (a := a) (b := 1) hb).2 (by rwa [map_one])
  rwa [one_mul] at this

theorem v049081 (h : v a ≤ v b) (n : ℕ) : v (a ^ n) ≤ v (b ^ n) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h n

theorem w165315 {n : ℕ} (hn : n ≠ 0) : v (a ^ n) < v (b ^ n) ↔ v a < v b := by
  rw [map_pow, map_pow, pow_lt_pow_iff_left₀ zero_le zero_le hn]

theorem v267889 (h : v a < v b) : b ≠ 0 := by
  rintro rfl; simp at h

theorem v339440 (v : Valuation K Γ) (n : ℕ) : v (n : K) ≤ 1 := natCast_mem v.integer n

theorem w265827 (v : Valuation K Γ) (n : ℤ) : v (n : K) ≤ 1 := intCast_mem v.integer n

theorem w984014 (v : Valuation K Γ) (n m : ℕ) : v ((n : K) ^ m) ≤ 1 := by
  rw [← Nat.cast_pow]; exact v339440 v _

end

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'} (h : w896417 p O) {a b : K}

local notation "v" => ValuationSubring.valuation O
local notation "v'" => ValuationSubring.valuation O'

include h

omit hp in
theorem w134549 {n : ℕ} (hn : n ≠ 0) : (n : K) ≠ 0 :=
  have := h.char
  Nat.cast_ne_zero.2 hn

theorem w569489 : (p : K) ≠ 0 := w134549 h hp.out.ne_zero

omit hp in
theorem w943403 : v (p : K) < 1 := (v339440 _ p).lt_of_ne fun e =>
  h.proper ((O.valuation_le_one_iff _).1 (by simp [e]))

omit hp in
theorem w215425 (hb : b ≠ 0) : v (p * b) < v b := w718029 (w943403 h) hb

theorem w290551 {n : ℕ} (hn : ¬ p ∣ n) : v (n : K) = 1 := by
  obtain ⟨s, t, e⟩ := Nat.isCoprime_iff_coprime.2 (hp.out.coprime_iff_not_dvd.2 hn)
  have e' : (s : K) * p + t * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → K) e
  refine (v339440 _ n).eq_of_not_lt fun h1 => ?_
  simpa [e'] using (v).map_add_lt ((w682903 (w265827 _ s) _).trans_lt (w943403 h))
    ((w682903 (w265827 _ t) _).trans_lt h1)

theorem w739387 (h1 : v a < v b) : v a ≤ v (p * b) := by
  have w277002 := v267889 h1
  obtain ⟨x, rfl⟩ : ∃ x, a = x * b := ⟨a / b, (div_mul_cancel₀ _ w277002).symm⟩
  rw [v908994 w277002]
  have h2 : v x < 1 := by simpa using (w702315 (b := 1) w277002).1 (by simpa using h1)
  obtain ⟨c, hc, y, hy, e⟩ := h.residue x ((O.valuation_le_one_iff _).1 h2.le)
  have h3 : v (p * y) ≤ v (p : K) := mul_comm y _ ▸ w682903 ((O.valuation_le_one_iff _).2 hy) _
  rcases c.eq_zero_or_pos with rfl | h0
  · simpa [e] using h3
  · have := (v).map_sub_lt h2 (h3.trans_lt (w943403 h))
    simp [e, w290551 h (Nat.not_dvd_of_pos_of_lt h0 hc)] at this

theorem v890808 {t : ℕ} (h1 : v (p ^ t * b) ≤ v a) (h2 : v a ≤ v b) :
    ∃ j : ℕ, v a = v (p ^ j * b) := by
  induction t generalizing b with
  | zero => exact ⟨0, le_antisymm (by simpa using h2) h1⟩
  | succ t ih =>
    rcases h2.eq_or_lt with e | e
    · exact ⟨0, by simpa using e⟩
    · obtain ⟨j, hj⟩ := ih (by rwa [← mul_assoc, ← pow_succ]) (w739387 h e)
      exact ⟨j + 1, by rwa [pow_succ, mul_assoc]⟩

theorem w658246 {n : ℕ} (hn : n ≠ 0) : v (n : K) = v ((p : K) ^ n.factorization p) := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.cast_mul, map_mul, w290551 h (Nat.not_dvd_ordCompl hp.out hn), mul_one, Nat.cast_pow]

theorem w688393 {z w : ℤ} (hz : z ≠ 0) (hw : w ≠ 0) :
    v (z : K) < v (w : K) ↔ w.natAbs.factorization p < z.natAbs.factorization p := by
  have : ∀ z : ℤ, v (z : K) = v (z.natAbs : K) := fun z => by
    rcases Int.natAbs_eq z with e | e <;> conv_lhs => rw [e]
    · rw [Int.cast_natCast]
    · rw [Int.cast_neg, Valuation.map_neg, Int.cast_natCast]
  rw [this, this, w658246 h (Int.natAbs_ne_zero.2 hz), w658246 h (Int.natAbs_ne_zero.2 hw),
    map_pow, map_pow,
    pow_lt_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 ((v).ne_zero_iff.2 (w569489 h))) (w943403 h)]

theorem w329509 (h' : w896417 p O') {z w : ℤ} (h1 : v (z : K) < v (w : K)) :
    v' (z : K') < v' (w : K') := by
  have hw : w ≠ 0 := by rintro rfl; simp at h1
  rcases eq_or_ne z 0 with rfl | hz
  · have := h'.char
    simpa [zero_lt_iff] using hw
  · exact (w688393 h' hz hw).2 ((w688393 h hz hw).1 h1)

omit hp in
theorem w117940 (m : ℕ) (ha : v a ≤ 1) : ∃ c : ℕ, v (a - c) ≤ v ((p : K) ^ m) := by
  induction m generalizing a with
  | zero => exact ⟨0, by simpa using ha⟩
  | succ m ih =>
    obtain ⟨c, -, y, hy, e⟩ := h.residue a ((O.valuation_le_one_iff _).1 ha)
    obtain ⟨d, hd⟩ := ih ((O.valuation_le_one_iff _).2 hy)
    refine ⟨c + p * d, ?_⟩
    convert v904578 hd (le_refl (v (p : K))) using 2
    · rw [e]; push_cast; ring
    · exact pow_succ _ _

theorem approx {n : ℕ} (hn : n ≠ 0) (ha : v a ≤ 1) : ∃ c : ℕ, v (a - c) < v (n : K) := by
  obtain ⟨c, hc⟩ := w117940 h (n.factorization p + 1) ha
  refine ⟨c, hc.trans_lt ?_⟩
  rw [w658246 h hn, pow_succ']
  exact w215425 h (pow_ne_zero _ (w569489 h))

omit hp in
theorem w053241 {g : K[X]} {s : K} (h0 : v (g.eval a) < v ((taylor a g).coeff 1 * s))
    (h1 : ∀ i, v ((taylor a g).coeff (i + 1) * s ^ i) ≤ v ((taylor a g).coeff 1)) :
    ∃ b, v (b - a) < v s ∧ g.eval b = 0 := by
  have d0 := v267889 h0
  have s0 := right_ne_zero_of_mul d0
  have d1 := zero_lt_iff.2 ((v).ne_zero_iff.2 d0)
  have e : ∀ i, v ((C ((taylor a g).coeff 1 * s)⁻¹ * (taylor a g).comp (C s * X)).coeff i) =
      v ((taylor a g).coeff i * s ^ i) / v ((taylor a g).coeff 1 * s) := fun i => by
    rw [coeff_C_mul, comp_C_mul_X_coeff, inv_mul_eq_div, map_div₀]
  have e0 : v ((taylor a g).coeff 0 * s ^ 0) / v ((taylor a g).coeff 1 * s) < 1 := by
    rwa [div_lt_one₀ d1, taylor_coeff_zero, pow_zero, mul_one]
  obtain ⟨t, ht, h2⟩ := h.root _ (fun i => (O.valuation_le_one_iff _).1 (by
    rw [e]
    rcases i with _ | i
    · exact e0.le
    · rw [div_le_one₀ d1, pow_succ, ← mul_assoc, v908994 s0]; exact h1 i))
    (by rwa [e]) (by rw [e, pow_one, div_self d1.ne'])
  refine ⟨t * s + a, by rw [add_sub_cancel_right]; exact w718029 ht s0, ?_⟩
  rw [eval_mul, eval_C, mul_eq_zero, inv_eq_zero, or_iff_right d0, eval_comp, taylor_eval] at h2
  rwa [eval_mul, eval_C, eval_X, mul_comm] at h2

omit hp in
theorem w392933 {n : ℕ} (h1 : v (a - b) < v (n ^ 2 * b)) : ∃ y, a = b * y ^ n := by
  have w277002 := right_ne_zero_of_mul (v267889 h1)
  have e : ∀ i, (taylor 1 (C b * X ^ n - C a)).coeff (i + 1) = n.choose (i + 1) * b := fun i => by
    rw [mul_comm _ b]
    simp [taylor_apply, coeff_X_add_one_pow]
  obtain ⟨y, -, hy⟩ := w053241 h (a := 1) (g := C b * X ^ n - C a) (s := n) (by
    rw [e 0]
    convert h1 using 1
    · rw [Valuation.map_sub_swap]; simp
    · simp only [zero_add, Nat.choose_one_right]; congr 1; ring) fun i => by
      rcases i with _ | i
      · simp
      · rw [e, e 0]
        convert w682903 (v339440 v (n.choose (i + 1 + 1) * n ^ i)) (n * b) using 2
        · push_cast; ring
        · simp
  exact ⟨y, by simpa [sub_eq_zero, eq_comm] using hy⟩

theorem w676752 {n : ℕ} (hn : n ≠ 0) (ha : v a = 1) :
    ∃ (c : ℕ) (y : K), v y = 1 ∧ a = c * y ^ n := by
  obtain ⟨c, hc⟩ := approx h (pow_ne_zero 2 hn) ha.le
  have h1 : v (c : K) = 1 := ((v).map_eq_of_sub_lt (by
    rw [Valuation.map_sub_swap, ha]; exact hc.trans_le (v339440 _ _))).trans ha
  obtain ⟨y, hy⟩ := w392933 h (n := n) (a := a) (b := c) (by simpa [h1] using hc)
  refine ⟨c, y, ?_, hy⟩
  rw [hy, map_mul, h1, one_mul, map_pow] at ha
  exact (pow_eq_one_iff_of_nonneg zero_le hn).1 ha

omit hp in
theorem v453658 {n : ℕ} (hn : n ≠ 0) (a : K) : ∃ i < n, ∃ y : K, v a = v ((p : K) ^ i * y ^ n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨i, hi, e⟩ := h.group n a
  exact ⟨i, Nat.lt_succ_of_le hi, e⟩

theorem w841282 {n : ℕ} (hn : n ≠ 0) (a : K) :
    ∃ (c : ℕ) (y : K), c ≠ 0 ∧ a = c * y ^ n := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨1, 0, one_ne_zero, by simp [hn]⟩
  obtain ⟨i, -, y, e⟩ := v453658 h hn a
  have h0 := (v).ne_zero_iff.2 ha
  obtain ⟨c, w, -, e'⟩ := w676752 h hn (a := a / (p ^ i * y ^ n))
    (by rw [map_div₀, ← e, div_self h0])
  rw [div_eq_iff ((v).ne_zero_iff.1 (e ▸ h0))] at e'
  refine ⟨c * p ^ i, w * y, mul_ne_zero ?_ (pow_ne_zero _ hp.out.ne_zero), ?_⟩
  · rintro rfl; exact ha (by simpa using e')
  · rw [e']; push_cast; ring

theorem w902572 : v a ≤ v b ↔ ∃ y, y ^ (p + 1) = b ^ (p + 1) + p * a ^ (p + 1) := by
  constructor
  · intro h1
    rcases eq_or_ne b 0 with rfl | w277002
    · obtain rfl : a = 0 := by simpa using h1
      exact ⟨0, by simp⟩
    obtain ⟨y, hy⟩ := w392933 h (n := p + 1) (a := b ^ (p + 1) + p * a ^ (p + 1))
      (b := b ^ (p + 1)) (by
        rw [add_sub_cancel_left, map_mul _ (_ ^ 2), map_pow,
          w290551 h (by simpa using hp.out.ne_one), one_pow, one_mul]
        exact (v904578 le_rfl (v049081 h1 _)).trans_lt (w215425 h (pow_ne_zero _ w277002)))
    exact ⟨b * y, by rw [hy, mul_pow]⟩
  · rintro ⟨y, hy⟩
    by_contra h1
    rw [not_le] at h1
    have a0 := pow_ne_zero (p + 1) (v267889 h1)
    have key : ∀ {z : K}, v z < v a → v (z ^ (p + 1)) < v (p * a ^ (p + 1)) := fun h2 => by
      refine (v049081 (w739387 h h2) _).trans_lt ?_
      rw [mul_pow, w702315 a0, pow_succ]
      exact w718029 (by rw [map_pow]; exact pow_lt_one₀ zero_le (w943403 h) hp.out.ne_zero) (w569489 h)
    have e := (v).map_add_eq_of_lt_right (key h1)
    rw [← hy] at e
    exact (key ((w165315 p.succ_ne_zero).1 (e.trans_lt (w215425 h a0)))).ne e

theorem w023801 (h' : w896417 p O') {n : ℕ} (hn : n ≠ 0) {c : ℤ} (h1 : ∃ y : K, y ^ n = c) :
    ∃ y : K', y ^ n = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, by simp [hn]⟩
  obtain ⟨y, hy⟩ := h1
  have w223984 : v y ≤ 1 := by
    have := w265827 v c
    rw [← hy, map_pow] at this
    exact (pow_le_one_iff_of_nonneg zero_le hn).1 this
  obtain ⟨b, hb⟩ := approx h (mul_ne_zero (pow_ne_zero 2 hn) (Int.natAbs_ne_zero.2 hc)) w223984
  have h2 : v ((b : K) ^ n - c) < v ((n : K) ^ 2 * c) := by
    rw [Valuation.map_sub_swap, ← hy, ← geom_sum₂_mul, hy]
    refine ((w682903 ((v).map_sum_le fun i _ => ?_) _).trans_lt hb).trans_eq ?_
    · exact (w682903 (by simpa using pow_le_one' w223984 i) _).trans (w984014 _ _ _)
    · rcases Int.natAbs_eq c with e | e <;> conv_rhs => rw [e]
      · simp only [Nat.cast_mul, Nat.cast_pow, Int.cast_natCast]
      · simp only [Nat.cast_mul, Nat.cast_pow, Int.cast_natCast, Int.cast_neg, mul_neg,
          Valuation.map_neg]
  have h3 : v' ((b : K') ^ n - c) < v' ((n : K') ^ 2 * c) := by
    exact_mod_cast w329509 h h' (z := b ^ n - c) (w := n ^ (2 : ℕ) * c) (by exact_mod_cast h2)
  obtain ⟨w, hw⟩ := w392933 h' h3
  have w579066 : w ^ n ≠ 0 := fun e => by
    rw [hw, e, mul_zero, zero_sub, Valuation.map_neg] at h3
    exact h3.not_ge (w682903 (w984014 _ _ _) _)
  exact ⟨b / w, by rw [div_pow, hw, mul_div_cancel_right₀ _ w579066]⟩

end w823596.w188379
