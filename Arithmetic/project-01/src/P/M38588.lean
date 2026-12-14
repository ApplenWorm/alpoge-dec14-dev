import P.M51473

namespace w823596.w188379

open Polynomial

variable {K K' : Type} [Field K] [Field K'] {p : ℕ} [hp : Fact p.Prime] {O : ValuationSubring K}
  {O' : ValuationSubring K'} {a b : K} {a' b' : K'}

local notation "v" => ValuationSubring.valuation O
local notation "v'" => ValuationSubring.valuation O'

structure w694117 (a : K) (a' : K') : Prop where
  zero : a = 0 ↔ a' = 0
  cls : ∀ n : ℕ, n ≠ 0 → ∃ (c : ℕ) (y : K) (y' : K'), c ≠ 0 ∧ a = c * y ^ n ∧ a' = c * y' ^ n

theorem w694117.symm (h : w694117 a a') : w694117 a' a :=
  ⟨h.1.symm, fun n hn => let ⟨c, y, y', h0, h1, h2⟩ := h.2 n hn; ⟨c, y', y, h0, h2, h1⟩⟩

theorem w086893 : w694117 (0 : K) (0 : K') :=
  ⟨by simp, fun n hn => ⟨1, 0, 0, one_ne_zero, by simp [hn], by simp [hn]⟩⟩

theorem w694117.mul (h : w694117 a a') (k : w694117 b b') : w694117 (a * b) (a' * b') :=
  ⟨by rw [mul_eq_zero, mul_eq_zero, h.1, k.1], fun n hn => by
    obtain ⟨c, y, y', h0, rfl, rfl⟩ := h.2 n hn
    obtain ⟨d, z, z', w450000, rfl, rfl⟩ := k.2 n hn
    exact ⟨c * d, y * z, y' * z', mul_ne_zero h0 w450000, by push_cast; ring, by push_cast; ring⟩⟩

theorem w694117.pow (h : w694117 a a') (i : ℕ) : w694117 (a ^ i) (a' ^ i) := by
  induction i with
  | zero => exact ⟨by simp, fun n _ => ⟨1, 1, 1, one_ne_zero, by simp, by simp⟩⟩
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h

variable (h : w896417 p O) (h' : w896417 p O')
include h h'

omit hp in
theorem w694117.v308409 (s : w694117 a a') : w694117 a⁻¹ a'⁻¹ :=
  ⟨by rw [inv_eq_zero, inv_eq_zero, s.1], fun n hn => by
    obtain ⟨c, y, y', h0, rfl, rfl⟩ := s.2 n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have := w134549 h h0
    have := w134549 h' h0
    refine ⟨c ^ n, (c : K)⁻¹ * y⁻¹, (c : K')⁻¹ * y'⁻¹, pow_ne_zero _ h0, ?_, ?_⟩ <;>
      rw [mul_inv, mul_pow, ← mul_assoc, ← inv_pow] <;> congr 1 <;> push_cast <;>
      rw [pow_succ] <;> field_simp <;> simp [*]⟩

theorem w694117.v485831 (s : w694117 a a') {n : ℕ} (hn : n ≠ 0) (h1 : ∃ y, y ^ n = a) : ∃ y, y ^ n = a' := by
  obtain ⟨z, hz⟩ := h1
  rcases eq_or_ne a 0 with a0 | a0
  · exact ⟨0, by simp [hn, s.1.1 a0]⟩
  obtain ⟨c, y, y', -, e, rfl⟩ := s.2 n hn
  obtain ⟨w, hw⟩ := w023801 h h' hn (c := c) ⟨z / y, by
    rw [div_pow, hz, div_eq_iff (right_ne_zero_of_mul (e ▸ a0)), e, Int.cast_natCast]⟩
  exact ⟨w * y', by rw [mul_pow, hw, Int.cast_natCast]⟩

theorem w345950 (h0 : a = 0 ↔ a' = 0)
    (h1 : ∀ n c : ℕ, n ≠ 0 → (∃ y, y ^ n = c * a) → ∃ y, y ^ n = c * a') : w694117 a a' :=
  ⟨h0, fun n hn => by
    obtain ⟨c, y, c0, e⟩ := w841282 h hn a
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨z, hz⟩ := h1 _ (c ^ n) hn ⟨c * y, by rw [e, Nat.succ_eq_add_one]; push_cast; ring⟩
    have := w134549 h' c0
    refine ⟨c, y, z / c, c0, e, ?_⟩
    rw [div_pow, hz, pow_succ]
    push_cast
    field_simp⟩

omit hp in
theorem w339351 (h1 : ∀ n : ℕ, n ≠ 0 → ∃ b b', w694117 b b' ∧ v (a - b) < v (n ^ 2 * b) ∧
    v' (a' - b') < v' (n ^ 2 * b')) : w694117 a a' := by
  constructor
  · obtain ⟨b, b', -, e, e'⟩ := h1 1 one_ne_zero
    refine iff_of_false ?_ ?_ <;> rintro rfl
    · simp at e
    · simp at e'
  · intro n hn
    obtain ⟨b, b', s, e, e'⟩ := h1 n hn
    obtain ⟨w, rfl⟩ := w392933 h e
    obtain ⟨w', rfl⟩ := w392933 h' e'
    obtain ⟨c, y, y', h0, rfl, rfl⟩ := s.2 n hn
    exact ⟨c, y * w, y' * w', h0, by ring, by ring⟩

variable {k : Type} [Field k] [Algebra k K] [Algebra k K']

local notation "ι" => algebraMap k K
local notation "ι'" => algebraMap k K'

variable (hs : ∀ c : k, w694117 (algebraMap k K c) (algebraMap k K' c))
include hs

theorem v171196 (c d : k) : v (ι c) ≤ v (ι d) ↔ v' (ι' c) ≤ v' (ι' d) := by
  have := hs (d ^ (p + 1) + p * c ^ (p + 1))
  simp only [map_add, map_mul, map_pow, map_natCast] at this
  rw [w902572 h, w902572 h']
  exact ⟨this.v485831 h h' p.succ_ne_zero, this.symm.v485831 h' h p.succ_ne_zero⟩

theorem v599491 (c d : k) : v (ι c) < v (ι d) ↔ v' (ι' c) < v' (ι' d) := by
  rw [← not_le, ← not_le, v171196 h h' hs]

omit hp h h' hs in
theorem w982453 {L Γ : Type} [Field L] [Algebra k L] [LinearOrderedCommGroupWithZero Γ]
    (w : Valuation L Γ) {y : L} (hy : y ≠ 0) (c : k) {d : k} (hd : d ≠ 0) (i m : ℕ) :
    (w (algebraMap k L c * y ^ i) < w (algebraMap k L d * y ^ (i + m)) ↔
      w (algebraMap k L (c / d)) < w (y ^ m)) ∧
    (w (algebraMap k L d * y ^ (i + m)) < w (algebraMap k L c * y ^ i) ↔
      w (y ^ m) < w (algebraMap k L (c / d))) := by
  have d0 := (_root_.map_ne_zero (algebraMap k L)).2 hd
  have h0 := mul_ne_zero d0 (pow_ne_zero i hy)
  rw [show algebraMap k L c * y ^ i = algebraMap k L (c / d) * (algebraMap k L d * y ^ i) by
      rw [map_div₀]; field_simp,
    show algebraMap k L d * y ^ (i + m) = y ^ m * (algebraMap k L d * y ^ i) by ring]
  exact ⟨w702315 h0, w702315 h0⟩

theorem v202846 {y : K} {y' : K'} (s : w694117 y y') (w253539 : y ≠ 0) {n : ℕ}
    (w938749 : ∀ m, m ≠ 0 → m < n → ∀ c, v (y ^ m) ≠ v (ι c))
    (cut : ∀ m, m ≠ 0 → ∀ c, (v (ι c) < v (y ^ m) → v' (ι' c) < v' (y' ^ m)) ∧
      (v (y ^ m) < v (ι c) → v' (y' ^ m) < v' (ι' c))) {g : k[X]} (hg : g.natDegree < n) :
    w694117 (aeval y g) (aeval y' g) := by
  rcases eq_or_ne g 0 with rfl | w586492
  · simpa using w086893
  have w346272 := mt s.1.2 w253539
  have key : ∀ i j, i ≠ j → i < n → j < n → ∀ c d : k, c ≠ 0 → d ≠ 0 →
      v (ι c * y ^ i) ≠ v (ι d * y ^ j) ∧
      (v (ι c * y ^ i) < v (ι d * y ^ j) → v' (ι' c * y' ^ i) < v' (ι' d * y' ^ j)) := by
    intro i j hij hi hj c d hc hd
    rcases lt_or_gt_of_ne hij with l | l
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l.le
      rw [ne_iff_lt_or_gt, (w982453 v w253539 c hd i m).1, (w982453 v w253539 c hd i m).2,
        (w982453 v' w346272 c hd i m).1]
      exact ⟨(w938749 m (by omega) (by omega) _).symm.lt_or_gt, (cut m (by omega) _).1⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le l.le
      rw [ne_iff_lt_or_gt, (w982453 v w253539 d hc j m).1, (w982453 v w253539 d hc j m).2,
        (w982453 v' w346272 d hc j m).2]
      exact ⟨(w938749 m (by omega) (by omega) _).lt_or_gt, (cut m (by omega) _).2⟩
  obtain ⟨i, hi, hm⟩ := g.support.exists_max_image (fun i => v (ι (g.coeff i) * y ^ i))
    (support_nonempty.2 w586492)
  have lt : ∀ j ∈ g.support, j < n := fun j hj => (le_natDegree_of_mem_supp j hj).trans_lt hg
  have nz : ∀ {N : ℕ}, N ≠ 0 → (N : k) * g.coeff i ≠ 0 := fun hN => mul_ne_zero
    (fun e => w134549 h hN (by rw [← map_natCast ι, e, map_zero])) (mem_support_iff.1 hi)
  refine w339351 h h' fun N hN => ⟨_, _, (hs (g.coeff i)).mul (s.pow i), ?_⟩
  have N2 := pow_ne_zero 2 hN
  have h1 : ∀ j ∈ g.support.erase i,
      v (ι (g.coeff j) * y ^ j) < v (ι ((N ^ 2 : ℕ) * g.coeff i) * y ^ i) := by
    intro j hj
    obtain ⟨w630743, w367541⟩ := Finset.mem_erase.1 hj
    by_contra h2
    rw [not_lt, map_mul ι, map_natCast, mul_assoc, map_mul, w658246 h N2, ← map_mul] at h2
    obtain ⟨t, ht⟩ := v890808 h h2 (hm j w367541)
    refine (key j i w630743 (lt j w367541) (lt i hi) _ _ (mem_support_iff.1 w367541)
      (nz (pow_ne_zero t hp.out.ne_zero))).1 ?_
    rw [ht, map_mul ι, map_natCast, Nat.cast_pow, mul_assoc]
  have h2 := fun j hj => (key j i (Finset.mem_erase.1 hj).1 (lt j (Finset.mem_erase.1 hj).2)
    (lt i hi) _ _ (mem_support_iff.1 (Finset.mem_erase.1 hj).2) (nz N2)).2 (h1 j hj)
  have h3 := (v).map_sum_lt ((v).ne_zero_iff.2
    (mul_ne_zero ((_root_.map_ne_zero ι).2 (nz N2)) (pow_ne_zero i w253539))) h1
  have h4 := (v').map_sum_lt ((v').ne_zero_iff.2
    (mul_ne_zero ((_root_.map_ne_zero ι').2 (nz N2)) (pow_ne_zero i w346272))) h2
  rw [Finset.sum_erase_eq_sub hi, map_mul (algebraMap k _), map_natCast, Nat.cast_pow,
    mul_assoc] at h3 h4
  simp only [aeval_def, eval₂_eq_sum, sum_def]
  exact ⟨h3, h4⟩

variable (hmax : ∀ (y : K) (y' : K'), IsAlgebraic k y →
  (∀ g : k[X], w694117 (aeval y g) (aeval y' g)) → y ∈ Set.range (algebraMap k K))
include hmax

theorem v451400 {y : K} (hy : ∃ n, n ≠ 0 ∧ ∃ c, v (y ^ n) = v (ι c)) : ∃ c, v y = v (ι c) := by
  classical
  rcases eq_or_ne y 0 with rfl | w253539
  · exact ⟨0, by simp⟩
  obtain ⟨hn, c, hc⟩ := Nat.find_spec hy
  have w938749 : ∀ m, m ≠ 0 → m < Nat.find hy → ∀ c, v (y ^ m) ≠ v (ι c) :=
    fun m m0 hm c e => Nat.find_min hy hm ⟨m0, c, e⟩
  generalize Nat.find hy = n at *
  have h0 := (v).ne_zero_iff.2 (pow_ne_zero n w253539)
  obtain ⟨a, w, hw, e⟩ := w676752 h hn (a := y ^ n / ι c) (by rw [map_div₀, ← hc, div_self h0])
  rw [div_eq_iff ((v).ne_zero_iff.1 (hc ▸ h0))] at e
  have w579066 : w ≠ 0 := by rintro rfl; simp at hw
  obtain ⟨z, d, hz, hd⟩ : ∃ z d, v z = v y ∧ z ^ n = ι d :=
    ⟨y / w, a * c, by simp [hw], by rw [div_pow, e, map_mul, map_natCast]; field_simp⟩
  have z0 : z ≠ 0 := by rintro rfl; exact w253539 (by simpa using hz.symm)
  have ex : ∀ N, N ≠ 0 → ∃ z' ∈ (nthRoots n (ι' d)).toFinset, ∃ (c : ℕ) (t : K) (t' : K'),
      c ≠ 0 ∧ z = c * t ^ N ∧ z' = c * t' ^ N := fun N hN => by
    obtain ⟨c, t, c0, e⟩ := w841282 h hN z
    have := w134549 h c0
    have := w134549 h' c0
    obtain ⟨t', ht⟩ := (hs (d / c ^ n)).v485831 h h' (mul_ne_zero hN hn) ⟨t, by
      rw [map_div₀, ← hd, e, map_pow, map_natCast, mul_pow, pow_mul]; field_simp⟩
    refine ⟨_, ?_, c, t, t', c0, e, rfl⟩
    rw [Multiset.mem_toFinset, mem_nthRoots (Nat.pos_of_ne_zero hn), mul_pow, ← pow_mul, ht,
      map_div₀, map_pow, map_natCast]
    field_simp
  obtain ⟨z', w617143, w020316⟩ : ∃ z' ∈ (nthRoots n (ι' d)).toFinset, ∀ N, N ≠ 0 →
      ∃ (c : ℕ) (t : K) (t' : K'), c ≠ 0 ∧ z = c * t ^ N ∧ z' = c * t' ^ N := by
    by_contra h1
    simp only [not_exists (p := fun z' => _ ∧ ∀ _, _), not_and, not_forall, exists_prop] at h1
    choose! N w966260 N2 using h1
    obtain ⟨z', w617143, c, t, t', c0, e, e'⟩ := ex _ (Finset.prod_ne_zero_iff.2 w966260)
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem N w617143
    rw [hq, pow_mul'] at e e'
    exact N2 z' w617143 ⟨c, _, _, c0, e, e'⟩
  rw [Multiset.mem_toFinset, mem_nthRoots (Nat.pos_of_ne_zero hn)] at w617143
  have s : w694117 z z' := ⟨by rw [← pow_eq_zero_iff hn, hd, ← pow_eq_zero_iff hn (a := z'), w617143,
    (hs d).1], w020316⟩
  have hm := monic_X_pow_sub_C d hn
  have r1 : aeval z (X ^ n - C d) = 0 := by simp [hd]
  have r2 : aeval z' (X ^ n - C d) = 0 := by simp [w617143]
  obtain ⟨c, hc⟩ := hmax z z' ⟨_, hm.ne_zero, r1⟩ fun g => by
    rw [← aeval_modByMonic_eq_self_of_root (p := g) r1, ← aeval_modByMonic_eq_self_of_root (p := g) r2]
    refine v202846 h h' hs s z0 (n := n) (fun m a b c => by
      rw [map_pow, hz, ← map_pow]; exact w938749 m a b c) (fun m _ c => ?_) ?_
    · rw [← w165315 hn, ← w165315 hn (a := z ^ m), ← w165315 hn (a := ι' c), ← w165315 hn (a := z' ^ m),
        pow_right_comm, pow_right_comm z', hd, w617143]
      simp only [← map_pow (algebraMap k _), v599491 h h' hs, imp_self, and_self]
    · refine (natDegree_modByMonic_lt g hm fun e => hn ?_).trans_eq natDegree_X_pow_sub_C
      rw [← natDegree_X_pow_sub_C (n := n) (r := d), e, natDegree_one]
  exact ⟨c, by rw [hc, hz]⟩

theorem w036810 {n : ℕ} (hn : n ≠ 0) (c : k) : ∃ i < n, ∃ w, v (ι c) = v (ι (p ^ i * w ^ n)) := by
  obtain ⟨i, hi, y, e⟩ := v453658 h hn (ι c)
  obtain ⟨w, hw⟩ := v451400 h h' hs hmax (y := y) ⟨n, hn, c / p ^ i, by
    rw [map_div₀, map_div₀, e, map_pow ι, map_natCast, ← map_div₀,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (w569489 h))]⟩
  exact ⟨i, hi, w, by simp [e, hw]⟩

end w823596.w188379
