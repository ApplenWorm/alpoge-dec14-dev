import P.M64388

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.v169275.P
open Finset

variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N n : ℕ} {π x y : Ω}
def w201609 (K : Subfield Ω) (w : ValuationSubring Ω) (c : ℕ → Ω) : Prop := ∀ i, c i ∈ K ∧ c i ∈ w
abbrev w942729 (c : ℕ → Ω) (x : Ω) (n : ℕ) : Ω := ∑ i ∈ range n, c i * x ^ i
theorem w201609.v509008 {c} (h : w201609 K w c) (hx : x ∈ w) (n : ℕ) : w942729 c x n ∈ w := sum_mem fun i _ => mul_mem (h i).2 (pow_mem hx i)
theorem w201609.w107538 {c} (h : w201609 K w c) : w201609 K w fun i => c (i + 1) * (i + 1 : ℕ) := fun i =>
  ⟨mul_mem (h _).1 (natCast_mem _ _), mul_mem (h _).2 (natCast_mem _ _)⟩

theorem v224196 (d : w943908 K L N) (w : ValuationSubring Ω) (hx : x ∈ L) (hy : y ∈ L) (h : N < n + n) : ∃ c c', w201609 K w c ∧ w201609 K w c' ∧
    (∃ i < n, w.valuation (c i) = 1 ∨ w.valuation (c' i) = 1) ∧ w942729 c x n = -(w942729 c' x n * y) := by
  obtain ⟨c, c1, ⟨i, c2, w915672⟩, w905775⟩ := w288535 d w (fun i => if i < n then x ^ i else x ^ (i - n) * y)
    (fun i => ite_mem.2 ⟨fun _ => pow_mem hx i, fun _ => mul_mem (pow_mem hx _) hy⟩) h
  refine ⟨c, fun i => c (n + i), c1, fun i => c1 _, ?_, eq_neg_of_add_eq_zero_left (.trans ?_ w905775)⟩
  · obtain a | a := lt_or_ge i n
    · exact ⟨i, a, .inl w915672⟩
    · exact ⟨i - n, by omega, .inr (by simpa only [Nat.add_sub_cancel' a] using w915672)⟩
  rw [sum_range_add, sum_mul]
  exact congrArg₂ _ (sum_congr rfl fun i a => by rw [if_pos (mem_range.1 a)]) (sum_congr rfl fun i _ => by simp [mul_assoc])

theorem w933271 {r : ℕ} (d : K ≤ L) (h : w322545 K w π) (hx : x ∈ L ∧ x ∈ w) (D : Fin r → Derivation ℤ Ω Ω)
    (h1 : ∀ i, D i π = 0 ∧ ∀ a ∈ K, a ∈ w → D i a ∈ w) {C : ℕ} (h2 : ∀ i, ∀ y ∈ L, y ∈ w → π ^ C * D i y ∈ w)
    (sp : ∀ y ∈ L, y ∈ w → ∃ c, w201609 K w c ∧ w.valuation (y - w942729 c x (n + 1)) ≤ w.valuation π) :
    ∀ y ∈ L, y ∈ w → ∃ c, w201609 K w c ∧ ∀ i, D i y - w942729 c x n * D i x ∈ w := fun y a b => by
  have k : ∀ M, ∃ c z, w201609 K w c ∧ z ∈ L ∧ z ∈ w ∧ y = w942729 c x (n + 1) + π ^ M * z := fun M => by
    induction M with
    | zero => exact ⟨0, y, fun _ => ⟨zero_mem _, zero_mem _⟩, a, b, by simp [w942729]⟩
    | succ M ih =>
      obtain ⟨c, z, c1, w617143, w020316, e⟩ := ih
      obtain ⟨c', c2, w915672⟩ := sp z w617143 w020316
      refine ⟨fun i => c i + π ^ M * c' i, _, fun i => ⟨add_mem (c1 i).1 (mul_mem (pow_mem h.1 M) (c2 i).1), add_mem (c1 i).2
        (mul_mem (pow_mem (w424625 h.2.2.1) M) (c2 i).2)⟩, div_mem (sub_mem w617143 (sum_mem fun i _ => mul_mem (d (c2 i).1)
          (pow_mem hx.1 i))) (d h.1), w269440 w915672, ?_⟩
      rw [e, pow_succ, mul_assoc, mul_div_cancel₀ _ h.2.1]
      simp only [w942729, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
      ring
  obtain ⟨c, z, c1, w617143, w020316, rfl⟩ := k C
  refine ⟨_, c1.w107538, fun i => ?_⟩
  rw [map_add, w187206, Derivation.leibniz, Derivation.leibniz_pow, (h1 i).1, add_right_comm, add_sub_cancel_right]
  simpa using add_mem (sum_mem fun j _ => mul_mem ((h1 i).2 _ (c1 j).1 (c1 j).2) (pow_mem hx.2 j)) (h2 i z w617143 w020316)

theorem bound {D : Derivation ℤ Ω Ω} {ρ v : Ω} {c} (hρ : ρ ∈ K) (h0 : D ρ = 0) (e : x ^ (n + 1) = ρ * v) (c1 : w201609 K w c)
    (c2 : D v - w942729 c x n * D x ∈ w) (w382937 : ∀ c : ℕ → Ω, (∀ i, c i ∈ K) → w.valuation (c n * x ^ n) ≤ w.valuation (w942729 c x (n + 1))) :
    w.valuation ((n + 1 : ℕ) * x ^ n * D x) ≤ w.valuation ρ := by
  have a := w382937 (fun i => if i = n then (n + 1 : ℕ) else -ρ * c i) fun i =>
    ite_mem.2 ⟨fun _ => natCast_mem _ _, fun _ => mul_mem (neg_mem hρ) (c1 i).1⟩
  rw [w942729, sum_range_succ, sum_congr rfl fun i a => by rw [if_neg (mem_range.1 a).ne, mul_assoc], ← mul_sum, if_pos rfl] at a
  have b := congrArg D e
  simp only [Derivation.leibniz, Derivation.leibniz_pow, h0, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at b
  rw [map_mul]
  refine (mul_le_mul_left a _).trans ?_
  rw [← map_mul, show (-ρ * w942729 c x n + (n + 1 : ℕ) * x ^ n) * D x = ρ * (D v - w942729 c x n * D x) by linear_combination b, map_mul]
  exact mul_le_of_le_one_right' (w389279 c2)

open Polynomial IsLocalRing in
theorem w502878 {p : ℕ} (hp : p.Prime) (h : w.valuation p < 1) (hx : x ∈ w) {a : Ω} (a1 : a ∈ K) (a2 : w.valuation (x ^ p - a) < 1)
    (a3 : ∀ b ∈ K, 1 ≤ w.valuation (x - b)) {c} (c1 : w201609 K w c) (c2 : w.valuation (w942729 c x p) < 1) : ∀ i < p, w.valuation (c i) < 1 := by
  have := Fact.mk hp
  have := w620971 hp h
  let F : Subfield (ResidueField w) := { (K.toSubring.comap w.subtype).map (residue w) with
    inv_mem' := by
      rintro _ ⟨b, w747348, rfl⟩
      by_cases z : residue w b = 0
      · exact ⟨0, K.zero_mem, by rw [z, inv_zero]; exact map_zero _⟩
      obtain ⟨u0, -, u⟩ := w626910.1 ((w389279 b.2).antisymm (not_lt.1 (mt (w768150 b).2 z)))
      exact ⟨⟨_, u⟩, K.inv_mem w747348, eq_inv_of_mul_eq_one_left (by
        rw [← map_mul, ← map_one (residue w)]; exact congrArg _ (Subtype.ext (inv_mul_cancel₀ u0)))⟩ }
  have w661122 : a ∈ w := sub_sub_cancel (x ^ p) a ▸ sub_mem (pow_mem hx p) (w424625 a2)
  have e : residue w ⟨x, hx⟩ ^ p = residue w ⟨a, w661122⟩ := by
    rw [← sub_eq_zero, ← map_pow, ← map_sub, w768150]; exact a2
  have m := minpoly.eq_of_irreducible_of_monic (A := F) (x := residue w ⟨x, hx⟩) (X_pow_sub_C_irreducible_of_prime hp
    (a := ⟨_, ⟨a, w661122⟩, a1, rfl⟩) fun ⟨_, b, w747348, rfl⟩ z => (a3 b w747348).not_gt ((w768150 (⟨x, hx⟩ - b)).1 (by
      rw [map_sub, sub_eq_zero]; exact frobenius_inj _ p (e.trans (congrArg Subtype.val z).symm))))
    (by simp only [map_sub, aeval_X_pow, aeval_C, sub_eq_zero]; exact e) (monic_X_pow_sub_C _ hp.ne_zero)
  have li := linearIndependent_pow (K := F) (residue w ⟨x, hx⟩)
  rw [← m, natDegree_X_pow_sub_C] at li
  refine fun i hi => (w768150 ⟨_, (c1 i).2⟩).1 (congrArg Subtype.val (Fintype.linearIndependent_iff.1 li
    (fun i => ⟨_, ⟨c i, (c1 i).2⟩, (c1 i).1, rfl⟩) ?_ ⟨i, hi⟩))
  refine .trans ?_ ((w768150 (∑ i : Fin p, ⟨c i, (c1 i).2⟩ * (⟨x, hx⟩ : w) ^ i.1)).2 (by simpa [w942729, sum_range] using c2))
  simp only [map_sum, map_mul, map_pow]
  rfl

theorem v254319 {p : ℕ} (hp : p.Prime) (h : w.valuation p < 1) (hx : x ∈ w) {a : Ω} (a2 : w.valuation (x ^ p - a) < 1) {c}
    (c1 : w201609 K w c) (n : ℕ) : w.valuation (w942729 c x n ^ p - w942729 (c · ^ p) a n) < 1 := by
  have := Fact.mk hp
  have := w620971 hp h
  have w661122 : a ∈ w := sub_sub_cancel (x ^ p) a ▸ sub_mem (pow_mem hx p) (w424625 a2)
  have e := (w768150 ((⟨x, hx⟩ : w) ^ p - ⟨a, w661122⟩)).2 a2
  rw [map_sub, map_pow, sub_eq_zero] at e
  have := (w768150 ((∑ i ∈ range n, ⟨c i, (c1 i).2⟩ * (⟨x, hx⟩ : w) ^ i) ^ p -
      ∑ i ∈ range n, (⟨c i, (c1 i).2⟩ : w) ^ p * (⟨a, w661122⟩ : w) ^ i)).1 (by
    simp only [map_sub, map_pow, map_sum, map_mul, sum_pow_char, mul_pow, ← e, ← pow_mul, mul_comm p, sub_self])
  simpa [w942729] using this

theorem w873529 {p i : ℕ} (hp : p.Prime) (h : w.valuation p < 1) (d : ¬ p ∣ i) : w.valuation i = 1 := by
  have := w620971 hp h
  exact by_contra fun n => d ((CharP.cast_eq_zero_iff _ p i).1 ((map_natCast (IsLocalRing.residue w) i).symm.trans
    ((w768150 (w := w) i).2 (w891295 (natCast_mem w i) n))))

theorem w616245 {p : ℕ} (hp : p.Prime) (h : w.valuation p < 1) (hy : y ∈ w) (n : ℕ) : n ≤ p + p → ∀ c, w201609 K w c →
    (∃ i < n, w.valuation (c i) = 1) → w.valuation (w942729 c y n) < 1 → (∃ n c, w201609 K w c ∧ w.valuation (w942729 c y (n + 1)) < 1 ∧
      w.valuation (w942729 (fun i => c (i + 1) * (i + 1 : ℕ)) y n) = 1) ∨ ∃ a ∈ K, w.valuation (y ^ p - a) < 1 := by
  induction n with
  | zero => exact fun _ _ _ ⟨_, a, _⟩ => absurd a (by omega)
  | succ n ih =>
    rintro l c c1 ⟨j, w630743, w367541⟩ w915672
    refine or_iff_not_imp_left.2 fun H => by_contra fun H' => ?_
    have k : ∀ i < n + 1, i ≠ 0 → i ≠ p → w.valuation (c i) < 1 := fun i a b b' => w891295 (c1 i).2 fun e => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b
      refine (ih (by omega) _ c1.w107538 ⟨i, by omega, ?_⟩ (w891295 (c1.w107538.v509008 hy n) fun e => H ⟨n, c, c1, w915672, e⟩)).elim H H'
      rw [map_mul, e, w873529 hp h fun d => b' (Nat.eq_of_dvd_of_lt_two_mul b d (by omega)), mul_one]
    have s : ∀ t ⊆ range (n + 1), (∀ i < n + 1, i ∉ t → w.valuation (c i) < 1) → w.valuation (∑ i ∈ t, c i * y ^ i) < 1 :=
      fun t a b => by
        rw [eq_sub_of_add_eq' (sum_sdiff (f := fun i => c i * y ^ i) a)]
        exact w.valuation.map_sub_lt w915672 (w.valuation.map_sum_lt one_ne_zero fun i e =>
          small (b i (mem_range.1 (mem_sdiff.1 e).1) (mem_sdiff.1 e).2) (pow_mem hy i))
    by_cases u : p < n + 1 ∧ w.valuation (c p) = 1
    · have := s {0, p} (by simp [insert_subset_iff, u.1]) fun i a b => k i a (fun e => b (by simp [e])) fun e => b (by simp [e])
      obtain ⟨u0, -, u⟩ := w626910.1 u.2
      refine H' ⟨-c 0 / c p, div_mem (neg_mem (c1 0).1) (c1 p).1, .trans_eq' (small this u) (congrArg _ ?_)⟩
      rw [sum_pair hp.ne_zero.symm]
      field_simp
      ring
    have k' : ∀ i < n + 1, i ≠ 0 → w.valuation (c i) < 1 := fun i a b =>
      (eq_or_ne i p).elim (fun e => w891295 (c1 i).2 fun z => u (e ▸ ⟨a, z⟩)) (k i a b)
    have := s {0} (by simp) fun i a b => k' i a (mt mem_singleton.2 b)
    exact ((eq_or_ne j 0).elim (fun e => by simpa [e] using this) (k' j w630743)).ne w367541

theorem lead (h : w322545 K w π) (hx : w.valuation x < 1) (e : w.valuation π = w.valuation x ^ n) :
    (∀ a ∈ K, ∀ b ∈ K, ∀ i < n, ∀ j < n, a ≠ 0 → w.valuation (a * x ^ i) = w.valuation (b * x ^ j) → i = j) ∧
    ∀ c : ℕ → Ω, (∀ i, c i ∈ K) → ∀ i < n, c i ≠ 0 → ∃ j < n, c j ≠ 0 ∧ w.valuation (c i * x ^ i) ≤ w.valuation (c j * x ^ j) ∧
      w.valuation (w942729 c x n - c j * x ^ j) < w.valuation (c j * x ^ j) := by
  have x0 : ∀ i < n, 0 < w.valuation x := fun i a => zero_lt_iff.2 fun z => h.2.1 (by
    rwa [z, zero_pow (by omega), map_eq_zero] at e)
  have w450000 : ∀ a ∈ K, ∀ b ∈ K, ∀ i j, i < j → j < n → b ≠ 0 → w.valuation (a * x ^ i) ≠ w.valuation (b * x ^ j) :=
    fun a a1 b w747348 i j l l' w277002 z => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt l
      rw [add_assoc, pow_add, mul_left_comm, mul_comm a, map_mul, map_mul, map_pow, mul_right_inj' (pow_pos (x0 _ l') i).ne',
        mul_comm b, map_mul, ← div_eq_iff (by simpa using w277002), ← map_div₀, map_pow] at z
      have := h.2.2.2.1 _ (div_mem a1 w747348) (z ▸ pow_lt_one₀ zero_le hx (by omega))
      rw [z, e] at this
      exact this.not_gt (pow_lt_pow_right_of_lt_one₀ (x0 _ l') hx (by omega))
  have k : ∀ a ∈ K, ∀ b ∈ K, ∀ i < n, ∀ j < n, a ≠ 0 → w.valuation (a * x ^ i) = w.valuation (b * x ^ j) → i = j :=
    fun a a1 b w747348 i w674330 j w630743 a0 z => (lt_trichotomy i j).elim (fun l => absurd z (w450000 a a1 b w747348 i j l w630743 fun w277002 => by
      simp [w277002, a0, (x0 i w674330).ne'] at z)) fun l => l.elim id fun l => absurd z.symm (w450000 b w747348 a a1 j i l w674330 a0)
  refine ⟨k, fun c c1 i w674330 c0 => ?_⟩
  obtain ⟨j, w630743, w367541⟩ := exists_max_image (range n) (fun i => w.valuation (c i * x ^ i)) ⟨i, mem_range.2 w674330⟩
  have p0 : w.valuation (c j * x ^ j) ≠ 0 := fun z => by simpa [z, c0, (x0 i w674330).ne'] using w367541 i (mem_range.2 w674330)
  have w271445 : c j ≠ 0 := fun z => p0 (by simp [z])
  refine ⟨j, mem_range.1 w630743, w271445, w367541 i (mem_range.2 w674330), ?_⟩
  rw [w942729, ← sum_erase_eq_sub w630743]
  exact w.valuation.map_sum_lt p0 fun l a => (w367541 l (mem_of_mem_erase a)).lt_of_ne fun z =>
    (mem_erase.1 a).1 (k _ (c1 j) _ (c1 l) j (mem_range.1 w630743) l (mem_range.1 (mem_of_mem_erase a)) w271445 z.symm).symm

theorem w751352 (hx : w.valuation x = 1) (I : ∀ c, w201609 K w c → w.valuation (w942729 c x n) < 1 → ∀ i < n, w.valuation (c i) < 1)
    (c : ℕ → Ω) (c1 : ∀ i, c i ∈ K) (i : ℕ) (hi : i < n) : w.valuation (c i * x ^ i) ≤ w.valuation (w942729 c x n) := by
  obtain ⟨j, w630743, w367541⟩ := exists_max_image (range n) (fun i => w.valuation (c i)) ⟨i, mem_range.2 hi⟩
  rw [map_mul, map_pow, hx, one_pow, mul_one]
  refine (w367541 i (mem_range.2 hi)).trans (not_lt.1 fun H => ?_)
  have w271445 := zero_le.trans_lt H
  refine (I (fun i => if i < n then c i / c j else 0) (fun i => ⟨ite_mem.2 ⟨fun _ => div_mem (c1 i) (c1 j), fun _ => zero_mem _⟩,
    ite_mem.2 ⟨fun a => w269440 (w367541 i (mem_range.2 a)), fun _ => zero_mem _⟩⟩) ?_ j (mem_range.1 w630743)).ne ?_
  · rw [w942729, sum_congr rfl fun i a => by rw [if_pos (mem_range.1 a), div_mul_eq_mul_div], ← sum_div, map_div₀, div_lt_one₀ w271445]
    exact H
  · rw [if_pos (mem_range.1 w630743), map_div₀, div_self w271445.ne']

theorem w178375 (hp : (n + 1).Prime) (d : w943908 K L (n + 1 + 1)) (h : w322545 K w π) (w573381 : w.valuation (n + 1 : ℕ) < 1) (hx : x ∈ L ∧ x ∈ w)
    {a : Ω} (a1 : a ∈ K) (a2 : w.valuation (x ^ (n + 1) - a) < 1) (a3 : ∀ b ∈ K, 1 ≤ w.valuation (x - b)) :
    (∀ y ∈ L, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧ ∀ y ∈ L, y ∈ w →
      (∃ a ∈ K, w.valuation (y ^ (n + 1) - a) < 1) ∧ ∃ c, w201609 K w c ∧ w.valuation (y - w942729 c x (n + 1)) < 1 := by
  have I := fun c => w502878 (c := c) hp w573381 hx.2 a1 a2 a3
  have w661122 : a ∈ w := sub_sub_cancel (x ^ (n + 1)) a ▸ sub_mem (pow_mem hx.2 _) (w424625 a2)
  have k : ∀ y ∈ L, y ∈ w → ∃ c c', w201609 K w c ∧ w201609 K w c' ∧ w.valuation (w942729 c' x (n + 1)) = 1 ∧
      w942729 c x (n + 1) = w942729 c' x (n + 1) * y := fun y b b' => by
    obtain ⟨c, c', c1, c2, ⟨i, w915672, w905775⟩, e⟩ := v224196 d w hx.1 (neg_mem b) (show _ < n + 1 + (n + 1) by have := hp.one_lt; omega)
    rw [mul_neg, neg_neg] at e
    exact ⟨c, c', c1, c2, by_contra fun z => w905775.elim (I c c1 (e ▸ small (w891295 (c2.v509008 hx.2 _) z) b') i w915672).ne
      (I c' c2 (w891295 (c2.v509008 hx.2 _) z) i w915672).ne, e⟩
  let S : Ω → Prop := fun y => ∃ c, w201609 K w c ∧ w.valuation (y - w942729 c x (n + 1)) < 1
  have s1 : ∀ b ∈ K, b ∈ w → ∀ y, S y → S (b * y) := fun b w747348 w583709 y ⟨c, c1, c2⟩ => ⟨fun i => b * c i, fun i =>
    ⟨mul_mem w747348 (c1 i).1, mul_mem w583709 (c1 i).2⟩, by simpa only [w942729, mul_comm _ b, mul_sub, mul_sum, mul_assoc] using small c2 w583709⟩
  have s2 : ∀ y, S y → S (x * y) := fun y ⟨c, c1, c2⟩ => ⟨fun i => i.casesOn (c n * a) c, fun i => i.casesOn
    ⟨mul_mem (c1 n).1 a1, mul_mem (c1 n).2 w661122⟩ c1, .trans_eq' (w.valuation.map_add_lt (small c2 hx.2) (small a2 (c1 n).2))
      (congrArg _ (by
        rw [w942729, w942729, sum_range_succ fun i => c i * x ^ i, sum_range_succ']
        simp only [pow_succ, ← mul_assoc, ← sum_mul, Nat.rec_zero]
        ring))⟩
  have w624511 : ∀ c, w201609 K w c → ∀ y, S y → S (w942729 c x (n + 1) * y) := fun c c1 y s => by
    rw [sum_mul]
    refine sum_induction _ S (fun y z ⟨c, c1, c2⟩ ⟨c', w915672, w905775⟩ => ⟨c + c', fun i => ⟨add_mem (c1 i).1 (w915672 i).1,
      add_mem (c1 i).2 (w915672 i).2⟩, ?_⟩) ⟨0, fun _ => ⟨zero_mem _, zero_mem _⟩, by simp [w942729]⟩ fun i _ => ?_
    · simpa only [w942729, Pi.add_apply, add_mul, sum_add_distrib, add_sub_add_comm] using w.valuation.map_add_lt c2 w905775
    · rw [mul_assoc]
      exact s1 _ (c1 i).1 (c1 i).2 _ (i.rec (by simpa) fun i ih => by rw [pow_succ', mul_assoc]; exact s2 _ ih)
  refine ⟨fun y b b' => ?_, fun y b b' => ?_⟩
  · obtain ⟨c, c', c1, c2, w915672, e⟩ := k y b (w424625 b')
    have v : w.valuation (w942729 c x (n + 1)) = w.valuation y := by rw [e, map_mul, w915672, one_mul]
    exact v ▸ w.valuation.map_sum_le fun i hi => (map_mul _ _ _).trans_le ((mul_le_of_le_one_right' (w389279 (pow_mem hx.2 i))).trans
      (h.2.2.2.1 _ (c1 i).1 (I c c1 (v ▸ b') i (mem_range.1 hi))))
  obtain ⟨c, c', c1, c2, w915672, e⟩ := k y b b'
  have f1 := v254319 hp w573381 hx.2 a2 c1 (n + 1)
  have f2 := v254319 hp w573381 hx.2 a2 c2 (n + 1)
  have m : ∀ {c}, w201609 K w c → w942729 (c · ^ (n + 1)) a (n + 1) ∈ K := fun c1 => sum_mem fun i _ => mul_mem (pow_mem (c1 i).1 _) (pow_mem a1 i)
  obtain ⟨u0, -, u⟩ := w626910.1 (w305471 (by rw [map_pow, w915672, one_pow]) (w.valuation.map_sub_swap _ _ ▸ f2))
  obtain ⟨c'', d1, d2⟩ := s1 _ (inv_mem (m c2)) u _ (n.rec (motive := fun j => S (w942729 c' x (n + 1) ^ j * w942729 c x (n + 1)))
    ⟨c, c1, by simp⟩ fun j ih => by rw [pow_succ', mul_assoc]; exact w624511 _ c2 _ ih)
  rw [e] at f1 d2
  refine ⟨⟨_, div_mem (m c1) (m c2), .trans_eq' (small (w.valuation.map_sub_lt f1 (small f2 (pow_mem b' (n + 1)))) u) (congrArg _ ?_)⟩,
    c'', d1, .trans_eq' (w.valuation.map_sub_lt d2 (small (small f2 u) b')) (congrArg _ ?_)⟩ <;> field_simp <;> ring

theorem w834216 [CharZero Ω] {r : ℕ} (hp : (n + 1).Prime) (d : w943908 K L (n + 1 + 1)) (h : w322545 K w π) (w573381 : w.valuation (n + 1 : ℕ) < 1)
    (H : ∀ x ∈ L, x ∈ w → ∀ a ∈ K, w.valuation (x ^ (n + 1) - a) < 1 → ∃ b ∈ K, w.valuation (x - b) < 1) (D : Fin r → Derivation ℤ Ω Ω)
    (h1 : ∀ i, D i π = 0 ∧ ∀ a ∈ K, a ∈ w → D i a ∈ w) {C : ℕ} (h2 : ∀ i, ∀ y ∈ L, y ∈ w → π ^ C * D i y ∈ w) :
    ∃ x, ∃ q ∈ w, w.valuation (n + 1 : ℕ) < w.valuation q ∧ (∀ i, q * D i x ∈ w) ∧ ∀ y ∈ L, y ∈ w → ∃ c ∈ w, ∀ i, D i y - c * D i x ∈ w := by
  obtain ⟨x, x1, w838305, w862646, e, e1, e2⟩ := w405995 d h
  have p1 := hp.one_lt
  have x0 : x ≠ 0 := fun z => h.2.1 (by simpa [z] using w862646 π (d.1 h.1) h.2.2.1)
  have v0 := w.valuation.pos_iff.2 x0
  have w482496 := w424625 w838305
  have st : ∀ y ∈ L, y ∈ w → ∃ z ∈ L, z ∈ w ∧ ∃ u ∈ w, ∀ i, D i y - u * (z * D i x + x * D i z) ∈ w := fun y a b => by
    obtain ⟨c, c1, c2, w915672⟩ := w288535 d w (y ^ ·) (pow_mem a) (Nat.lt_succ_self _)
    obtain ⟨m, c, c1, c2, w915672⟩ := (w616245 hp w573381 b _ (by omega) c c1 c2 (by simp [w942729, w915672])).elim id fun ⟨a', a1, a2⟩ =>
      (H y a b a' a1 a2).elim fun c c' => ⟨1, fun i => i.casesOn (-c) fun _ => 1, fun i => i.casesOn ⟨neg_mem c'.1, neg_mem
        (sub_sub_cancel y c ▸ sub_mem b (w424625 c'.2))⟩ fun _ => ⟨one_mem _, one_mem _⟩, by
          simpa [w942729, sum_range_succ, neg_add_eq_sub] using c'.2, by simp [w942729]⟩
    have m1 : w942729 c y (m + 1) ∈ L := sum_mem fun i _ => mul_mem (d.1 (c1 i).1) (pow_mem a i)
    obtain ⟨u0, -, u⟩ := w626910.1 w915672
    refine ⟨_, div_mem m1 x1, w269440 (w862646 _ m1 c2), _, u, fun i => ?_⟩
    rw [← smul_eq_mul _ (D i x), ← smul_eq_mul x, ← Derivation.leibniz, div_mul_cancel₀ _ x0, w187206, mul_add,
      inv_mul_cancel_left₀ u0, sub_add_cancel_right]
    exact neg_mem (mul_mem u (sum_mem fun j _ => mul_mem ((h1 i).2 _ (c1 j).1 (c1 j).2) (pow_mem b j)))
  have lin : ∀ y ∈ L, y ∈ w → ∃ c ∈ w, ∀ i, D i y - c * D i x ∈ w := by
    have k : ∀ M, ∀ y ∈ L, y ∈ w → ∃ z ∈ L, z ∈ w ∧ ∃ c ∈ w, ∃ u ∈ w, ∀ i, D i y - c * D i x - u * (x ^ M * D i z) ∈ w := fun M y a b =>
      M.rec ⟨y, a, b, 0, zero_mem _, 1, one_mem _, by simp⟩ fun M ⟨z, w617143, w020316, c, c1, u, u1, ih⟩ => by
        obtain ⟨z', w209388, w574720, u', w780697, f⟩ := st z w617143 w020316
        refine ⟨z', w209388, w574720, _, add_mem c1 (mul_mem (mul_mem u1 (pow_mem w482496 M)) (mul_mem w780697 w574720)), _, mul_mem u1 w780697, fun i => ?_⟩
        convert add_mem (ih i) (mul_mem (mul_mem u1 (pow_mem w482496 M)) (f i)) using 1
        rw [pow_succ]
        ring
    intro y a b
    obtain ⟨z, w617143, w020316, c, c1, u, u1, f⟩ := k (e * C) y a b
    refine ⟨c, c1, fun i => ?_⟩
    have : x ^ (e * C) * D i z ∈ w := (w.valuation_le_one_iff _).1 (le_of_eq_of_le (by
      simp only [map_mul, map_pow, e2, pow_mul]) (w389279 (h2 i z w617143 w020316)))
    simpa only [sub_add_cancel] using add_mem (f i) (mul_mem u1 this)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 from fun z => h.2.2.1.ne (by rw [e2, z, pow_zero]))
  replace e2 : w.valuation π = w.valuation x ^ (e + 1) := e2
  have w479769 := div_mem (pow_mem x1 (e + 1)) (d.1 h.1)
  have w285451 : x ^ (e + 1) / π ∈ w := w269440 (by rw [map_pow, e2])
  have ev := (mul_div_cancel₀ (x ^ (e + 1)) h.2.1).symm
  by_cases t : n + 1 ∣ e + 1
  · obtain rfl : e = n := Nat.succ_injective (Nat.eq_of_dvd_of_lt_two_mul e.succ_ne_zero t (by omega))
    obtain ⟨l1, w079641⟩ := lead h w838305 e2
    have f1 : ∀ y ∈ L, y ∈ w → ∃ b, (b ∈ K ∧ b ∈ w) ∧ w.valuation (y - b) < 1 := fun y a b => by
      by_cases u : w.valuation y = 1
      swap
      · exact ⟨0, ⟨zero_mem _, zero_mem _⟩, (sub_zero y).symm ▸ w891295 b u⟩
      obtain ⟨c, c', c1, c2, ⟨i, w915672, w905775⟩, f⟩ := v224196 d w x1 (neg_mem a) (show _ < e + 1 + (e + 1) by omega)
      rw [mul_neg, neg_neg] at f
      have v : w.valuation (w942729 c x (e + 1)) = w.valuation (w942729 c' x (e + 1)) := by rw [f, map_mul, u, mul_one]
      have nz : ∀ {c}, w201609 K w c → (w.valuation (w942729 c x (e + 1)) ≠ 0 ↔ ∃ i < e + 1, c i ≠ 0) := fun {c} c1 =>
        ⟨fun z => by_contra fun z' => z (by
          rw [w942729, sum_eq_zero fun i a => by rw [not_not.1 fun b => z' ⟨i, mem_range.1 a, b⟩, zero_mul], map_zero]),
          fun ⟨i, a, b⟩ => (w079641 c (c1 · |>.1) i a b).elim fun j g => by
            rw [w.valuation.map_eq_of_sub_lt g.2.2.2]; exact (zero_le.trans_lt g.2.2.2).ne'⟩
      have n1 : w.valuation (w942729 c x (e + 1)) ≠ 0 := w905775.elim (fun z => (nz c1).2 ⟨i, w915672, (w626910.1 z).1⟩)
        fun z => v ▸ (nz c2).2 ⟨i, w915672, (w626910.1 z).1⟩
      obtain ⟨_, g1, g2⟩ := (nz c1).1 n1
      obtain ⟨_, w731638, w969539⟩ := (nz c2).1 (v ▸ n1)
      obtain ⟨j, w630743, w271445, -, w367541⟩ := w079641 c (c1 · |>.1) _ g1 g2
      obtain ⟨k, w456038, w450000, -, w475049⟩ := w079641 c' (c2 · |>.1) _ w731638 w969539
      rw [w.valuation.map_eq_of_sub_lt w367541, w.valuation.map_eq_of_sub_lt w475049] at v
      obtain rfl := l1 _ (c1 j).1 _ (c2 k).1 j w630743 k w456038 w271445 v
      have g := w.valuation.map_sub_lt (w367541.trans_eq v) (show w.valuation ((w942729 c' x (e + 1) - c' j * x ^ j) * y) < _ by
        rwa [map_mul, u, mul_one])
      rw [← div_lt_one₀ (zero_le.trans_lt w475049), ← map_div₀, f, show (w942729 c' x (e + 1) * y - c j * x ^ j -
        (w942729 c' x (e + 1) - c' j * x ^ j) * y) / (c' j * x ^ j) = y - c j / c' j by field_simp; ring] at g
      exact ⟨_, ⟨div_mem (c1 j).1 (c2 j).1, sub_sub_cancel y (c j / c' j) ▸ sub_mem b (w424625 g)⟩, g⟩
    obtain ⟨c, c1, c2⟩ := w933271 (n := e) d.1 h ⟨x1, w482496⟩ D h1 h2 (fun y a b => by
      rw [e2]
      induction e + 1 generalizing y with
      | zero => exact ⟨0, fun _ => ⟨zero_mem _, zero_mem _⟩, by simpa [w942729] using b⟩
      | succ M ih =>
        obtain ⟨c, c1, c2⟩ := f1 y a b
        obtain ⟨c', w915672, w905775⟩ := ih _ (div_mem (sub_mem a (d.1 c1.1)) x1) (w269440 (w862646 _ (sub_mem a (d.1 c1.1)) c2))
        refine ⟨fun i => i.casesOn c c', fun i => i.casesOn c1 w915672, le_of_eq_of_le ?_ ((mul_le_mul_left w905775 _).trans_eq (pow_succ _ _).symm)⟩
        rw [← map_mul, sub_mul, div_mul_cancel₀ _ x0, w942729, sum_range_succ', sum_mul]
        simp [pow_succ, mul_assoc, sub_sub, add_comm]) _ w479769 w285451
    refine ⟨x, _, w269440 (w862646 _ (natCast_mem L _) w573381), ?_, fun i => (w.valuation_le_one_iff _).1 ?_, lin⟩
    · rw [map_div₀, lt_div_iff₀ v0]
      exact mul_lt_of_lt_one_right (w.valuation.pos_iff.2 (Nat.cast_ne_zero.2 e.succ_ne_zero)) w838305
    have := bound h.1 (h1 i).1 ev c1 (c2 i) fun c a => by
      by_cases z : c e = 0
      · simp [z]
      exact (w079641 c a e e.lt_succ_self z).elim fun j g => g.2.2.1.trans_eq (w.valuation.map_eq_of_sub_lt g.2.2.2).symm
    rw [div_mul_eq_mul_div, map_div₀, div_le_one₀ v0, ← mul_le_mul_iff_left₀ (pow_pos v0 e), ← pow_succ', ← e2, ← map_pow,
      ← map_mul, mul_right_comm]
    exact this
  obtain ⟨c, c1, c2⟩ := lin _ w479769 w285451
  refine ⟨x, 1, one_mem _, by rwa [map_one], fun i => (w.valuation_le_one_iff _).1 ?_, lin⟩
  have b := congrArg (D i) ev
  simp only [Derivation.leibniz, Derivation.leibniz_pow, (h1 i).1, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at b
  have q : w.valuation (π / x ^ e) < 1 := by rwa [map_div₀, e2, map_pow, pow_succ, mul_div_cancel_left₀ _ (pow_pos v0 e).ne']
  have u1 : w.valuation ((e + 1 : ℕ) - π / x ^ e * c) = 1 := w305471 (w873529 hp w573381 t) (by
    rw [sub_sub_cancel_left, Valuation.map_neg]; exact small q c1)
  refine le_of_eq_of_le (b := w.valuation (((e + 1 : ℕ) - π / x ^ e * c) * D i x)) (by rw [map_mul, map_mul, u1, map_one])
    (le_of_eq_of_le (congrArg _ ?_) (small q (c2 i)).le)
  generalize D i (x ^ (e + 1) / π) = z at b ⊢
  field_simp
  linear_combination b

open Matrix in
theorem w301269 : w811198 := by
  intro Ω _ _ K L w π p hp d h w573381 r D t H
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have lt : ∀ {a : w.ValueGroup} {P : Prop}, a < 1 → a ≤ 1 ∧ (a = 1 → P) := fun a => ⟨a.le, fun e => absurd e a.ne⟩
  obtain _ | r := r
  · exact lt (by rwa [det_isEmpty, mul_one])
  have h1 := fun i => And.intro (H i).1 (H i).2.2.2
  obtain ⟨C, h2⟩ : ∃ C : ℕ, ∀ i, ∀ y ∈ L, y ∈ w → π ^ C * D i y ∈ w := by
    choose C hC using fun i => v832321 Ω K L w π _ d h (D i).toLinearMap.toAddMonoidHom (fun a _ b _ _ _ => by simp) (h1 i).2
    refine ⟨univ.sup C, fun i y a b => ?_⟩
    obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le' (le_sup (f := C) (mem_univ i))
    rw [e, pow_add, mul_assoc]
    exact mul_mem (pow_mem (w424625 h.2.2.1) j) (hC i y a b)
  by_cases I : ∀ x ∈ L, x ∈ w → ∀ a ∈ K, w.valuation (x ^ (n + 1) - a) < 1 → ∃ b ∈ K, w.valuation (x - b) < 1
  · obtain ⟨x, q, w087246, w105579, w358612, w862949⟩ := w834216 hp d h w573381 I D h1 h2
    obtain ⟨D', a, -, b⟩ := w581994 D w087246 w358612
    have := w389279 (w835024 (A := of fun i b => D' i (t b)) fun i j => b _ (w862949 _ (H j).2.1 (H j).2.2.1) i)
    rw [a, map_mul] at this
    rw [map_mul]
    obtain z | z := (zero_le (a := w.valuation (of fun i b => D i (t b)).det)).eq_or_lt
    · exact lt (by rw [← z, mul_zero]; exact zero_lt_one)
    · exact lt ((mul_lt_mul_of_pos_right w105579 z).trans_le this)
  push Not at I
  obtain ⟨x, x1, w838305, a, a1, a2, a3⟩ := I
  obtain ⟨e1, e2⟩ := w178375 hp d h w573381 ⟨x1, w838305⟩ a1 a2 a3
  have ex := w933271 d.1 h ⟨x1, w838305⟩ D h1 h2 fun y a b => (e2 y a b).2.imp fun c g => ⟨g.1, e1 _ (sub_mem a (sum_mem fun i _ =>
    mul_mem (d.1 (g.1 i).1) (pow_mem x1 i))) g.2⟩
  have w766109 : w.valuation x = 1 := (w389279 w838305).antisymm (sub_zero x ▸ a3 0 (zero_mem _))
  have w322294 : ∀ i, (n + 1 : ℕ) * D i x ∈ w := fun i => by
    obtain ⟨c, c1, c2⟩ := ex _ (pow_mem x1 (n + 1)) (pow_mem w838305 _)
    have := bound (one_mem K) (D i).map_one_eq_zero (one_mul _).symm c1 (c2 i) fun c g =>
      w751352 w766109 (fun c => w502878 hp w573381 w838305 a1 a2 a3) c g n n.lt_succ_self
    rwa [mul_right_comm, map_mul, map_pow, w766109, one_pow, mul_one, map_one, w.valuation_le_one_iff] at this
  have lin : ∀ y ∈ L, y ∈ w → ∃ c ∈ w, ∀ i, D i y - c * D i x ∈ w := fun y a b => (ex y a b).elim fun c g => ⟨_, g.1.v509008 w838305 n, g.2⟩
  obtain ⟨D', w747348, w583709, w462446⟩ := w581994 D (natCast_mem w _) w322294
  have w810668 := fun i j => w462446 _ (lin _ (H j).2.1 (H j).2.2.1) i
  have dp : ∀ (D : Derivation ℤ Ω Ω) y, D π = 0 → D y = π * D (y / π) := fun D y z => by
    rw [← smul_eq_mul, ← add_zero (π • _), ← smul_zero (y / π), ← z, ← Derivation.leibniz, mul_div_cancel₀ _ h.2.1]
  refine ⟨w747348 t ▸ w389279 (w835024 w810668), fun e => ⟨⟨e1, fun y a b => (e2 y a b).1, by_contra fun z => ?_⟩,
    v255836 hp w573381 D' t (fun i => ⟨(H i).2.1, (H i).2.2.1⟩) w810668 (fun i y a b => ?_) (w747348 t ▸ e)⟩⟩
  · push Not at z
    obtain ⟨D'', c1, -, c2⟩ := w581994 (x := π * x) D (w269440 (e1 _ (natCast_mem L _) w573381)) fun i => by
      rw [dp _ _ (H i).1, mul_div_cancel_left₀ _ h.2.1, ← mul_assoc, div_mul_cancel₀ _ h.2.1]; exact w322294 i
    have := small h.2.2.1 (w835024 (A := of fun i b => D'' i (t b)) fun i j => c2 _ (by
      obtain ⟨a, a1, a2⟩ := z j
      have m := sub_mem (H j).2.1 (d.1 a1)
      obtain ⟨c, g1, g2⟩ := lin _ (div_mem m (d.1 h.1)) (w269440 (e1 _ m a2))
      refine ⟨c, g1, fun i => ?_⟩
      convert add_mem ((h1 i).2 a a1 (sub_sub_cancel (t j) a ▸ sub_mem (H j).2.2.1 (w424625 a2))) (mul_mem (w424625 h.2.2.1) (g2 i)) using 1
      rw [mul_sub, ← dp _ _ (H i).1, dp _ (π * x) (H i).1, mul_div_cancel_left₀ _ h.2.1, map_sub]
      ring) i)
    rw [c1, ← mul_assoc, mul_div_cancel₀ _ h.2.1] at this
    exact this.ne e
  · rw [dp _ y (w583709 π (fun i => (H i).1) i)]
    exact small h.2.2.1 (w462446 _ (lin _ (div_mem a (d.1 h.1)) (w269440 (e1 y a b))) i)

end w581521.v169275.P
