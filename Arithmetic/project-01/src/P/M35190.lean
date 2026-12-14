module
public import P.M12944

@[expose] public section

namespace w439130.V.w121505

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {n : ℕ}

omit [CharZero Ω] in
private theorem w696239 {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a + b) < 1 :=
  Valuation.map_add_lt _ ha hb

omit [CharZero Ω] in
private theorem w146846 {a b : Ω} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  (Valuation.map_sub _ a b).trans_lt (max_lt ha hb)

omit [CharZero Ω] in
private theorem w986015 {a b : Ω} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_left' ha).trans_lt hb

omit [CharZero Ω] in
private theorem w138763 (𝒲 : v413650 O n) {y : Ω} (hy : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h => 𝒲.ne_zero (h ▸ hy)

private theorem w594848 (𝒲 : v413650 O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : y ∈ 𝒲.H)
    (hy' : y' ∈ 𝒲.H) :
    O.valuation ((D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y')) < 1 := by
  have h0 := w138763 𝒲 hy
  have w918091 := w138763 𝒲 hy'
  have key : (D (y * y') / (y * y') - 𝒲.ch (y * y')) - (D y / y - 𝒲.ch y) -
      (D y' / y' - 𝒲.ch y') = -(𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, Valuation.map_neg]
  exact (𝒲.mul y hy y' hy').2

private theorem w479434 (𝒲 : v413650 O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.w623087 D y)
    (hy' : 𝒲.w623087 D y') : 𝒲.w623087 D (y * y') := by
  unfold v413650.w623087 at *
  rcases hy with rfl | ⟨w157985, hy⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨w085387, hy'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y w157985 y' w085387).1, ?_⟩
  have h := w696239 (w696239 (w594848 𝒲 D w157985 w085387) hy) hy'
  convert h using 2
  ring

private theorem w244725 (𝒲 : v413650 O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : 𝒲.w623087 D y) :
    𝒲.w623087 D y⁻¹ := by
  unfold v413650.w623087 at *
  rcases hy with rfl | ⟨w157985, hy⟩
  · exact Or.inl inv_zero
  have hinv := 𝒲.inv y w157985
  refine Or.inr ⟨hinv, ?_⟩
  have h1 := w594848 𝒲 D w157985 hinv
  rw [mul_inv_cancel₀ (w138763 𝒲 w157985), Derivation.map_one_eq_zero, zero_div,
    zero_sub] at h1
  have hn := (Valuation.map_neg O.valuation _).trans_lt h1
  have w313712 : O.valuation (𝒲.ch 1) < 1 := (𝒲.unit 1 (map_one _)).2
  convert w146846 (w146846 hn hy) w313712 using 2
  ring

omit [CharZero Ω] in
private theorem w429811 (𝒲 : v413650 O n) {z s : Ω} (hz : z ∈ 𝒲.H) (hs : s ∈ 𝒲.H)
    (hle : O.valuation (z / s) ≤ 1) : O.valuation (z / s * (𝒲.ch z - 𝒲.ch s)) < 1 := by
  rcases hle.lt_or_eq with h | h
  · rw [mul_comm]
    refine w986015 ?_ h
    exact (Valuation.map_sub _ _ _).trans (max_le ((O.valuation_le_one_iff _).2
      (𝒲.integral z hz)) ((O.valuation_le_one_iff _).2 (𝒲.integral s hs)))
  · obtain ⟨hq, hch⟩ := 𝒲.unit (z / s) h
    have hm := (𝒲.mul s hs (z / s) hq).2
    have w240261 : s * (z / s) = z := by field_simp [w138763 𝒲 hs]
    rw [w240261] at hm
    refine w986015 h.le ?_
    convert w696239 hm hch using 2
    ring

private theorem w920214 (𝒲 : v413650 O n) (D : Derivation ℚ Ω Ω) {y y' : Ω} (hy : 𝒲.w623087 D y)
    (hy' : 𝒲.w623087 D y') (hs : y + y' ∈ 𝒲.H)
    (hle : O.valuation y ≤ O.valuation (y + y')) : 𝒲.w623087 D (y + y') := by
  unfold v413650.w623087 at *
  rcases hy with rfl | ⟨w157985, hy⟩
  · simpa using hy'
  rcases hy' with rfl | ⟨w085387, hy'⟩
  · simpa using Or.inr (a := y = 0) ⟨w157985, hy⟩
  refine Or.inr ⟨hs, ?_⟩
  have h0 := w138763 𝒲 w157985
  have w918091 := w138763 𝒲 w085387
  have hs0 := w138763 𝒲 hs
  have hvs : O.valuation (y + y') ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have ht : O.valuation (y / (y + y')) ≤ 1 := by
    have h2 : O.valuation (y / (y + y')) * O.valuation (y + y') = O.valuation y := by
      rw [← map_mul, div_mul_cancel₀ _ hs0]
    by_contra hc
    replace hc := not_le.1 hc
    have h3 : 1 * O.valuation (y + y') < O.valuation (y / (y + y')) * O.valuation (y + y') :=
      mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hvs)
    rw [one_mul, h2] at h3
    exact absurd hle (not_le.2 h3)
  have ht' : O.valuation (y' / (y + y')) ≤ 1 := by
    have h4 : y' / (y + y') = 1 - y / (y + y') := by field_simp; ring
    rw [h4]
    exact (Valuation.map_sub _ _ _).trans (max_le (map_one _).le ht)
  have e1 := w986015 ht hy
  have e2 := w986015 ht' hy'
  have w087246 := w429811 𝒲 w157985 hs ht
  have w105579 := w429811 𝒲 w085387 hs ht'
  have key : D (y + y') / (y + y') - 𝒲.ch (y + y') =
      y / (y + y') * (D y / y - 𝒲.ch y) + y' / (y + y') * (D y' / y' - 𝒲.ch y') +
      (y / (y + y') * (𝒲.ch y - 𝒲.ch (y + y')) +
        y' / (y + y') * (𝒲.ch y' - 𝒲.ch (y + y'))) := by
    rw [map_add]
    field_simp
    ring
  rw [key]
  exact w696239 (w696239 e1 e2) (w696239 w087246 w105579)

private theorem w575391 (𝒲 : v413650 O n) (D : Derivation ℚ Ω Ω) {y : Ω} (hy : y ∈ 𝒲.H)
    (k : ℕ) : y ^ (k + 1) ∈ 𝒲.H ∧ O.valuation ((D (y ^ (k + 1)) / y ^ (k + 1) -
      𝒲.ch (y ^ (k + 1))) - ((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
  induction k with
  | zero => simp [hy]
  | succ k ih =>
    obtain ⟨hk, he⟩ := ih
    have hm := 𝒲.mul (y ^ (k + 1)) hk y hy
    rw [← pow_succ] at hm
    refine ⟨hm.1, ?_⟩
    have hd := w594848 𝒲 D hk hy
    rw [← pow_succ] at hd
    convert w696239 hd he using 2
    push_cast
    ring

private theorem w995952 (𝒲 : v413650 O n) (D : Derivation ℚ Ω Ω) (y : Ω) (j : ℕ) (hj : 0 < j)
    (hjn : j ≤ n) (w752278 : 𝒲.w623087 D (y ^ j)) : 𝒲.w623087 D y := by
  unfold v413650.w623087 at *
  rcases w752278 with h | ⟨hH, he⟩
  · exact Or.inl ((pow_eq_zero_iff hj.ne').1 h)
  have w157985 := 𝒲.root y j hj hjn hH
  refine Or.inr ⟨w157985, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hp := (w575391 𝒲 D w157985 k).2
  have w573381 : O.valuation (((k + 1 : ℕ) : Ω) * (D y / y - 𝒲.ch y)) < 1 := by
    convert w146846 he hp using 2
    ring
  rwa [map_mul, 𝒲.nat (k + 1) hj hjn, one_mul] at w573381

private theorem w771550 (𝒲 : v413650 O n) (D : Derivation ℚ Ω Ω) (y : Ω)
    (hy : y ∈ 𝒲.H) (w598112 : y ∈ O) : O.valuation (D y - y * (D y / y - 𝒲.ch y)) < 1 := by
  have h0 := w138763 𝒲 hy
  have key : D y - y * (D y / y - 𝒲.ch y) = y * 𝒲.ch y := by
    rw [mul_sub, mul_div_cancel₀ _ h0]
    ring
  rw [key]
  by_cases hu : O.valuation y = 1
  · exact w986015 hu.le (𝒲.unit y hu).2
  · have hlt : O.valuation y < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 w598112) hu
    rw [mul_comm]
    exact w986015 ((O.valuation_le_one_iff _).2 (𝒲.integral y hy)) hlt

omit [CharZero Ω] in
private theorem w804655 {g : Polynomial Ω} {y : Ω} (hg : g ≠ 0) (hy : y ≠ 0)
    (w432456 : g.eval y = 0) : ∃ i ∈ g.support, ∃ j ∈ g.support, j < i ∧
      O.valuation (g.coeff i * y ^ i) = O.valuation (g.coeff j * y ^ j) := by
  obtain ⟨k₀, hk₀, hmax⟩ := g.support.exists_max_image
    (fun k => O.valuation (g.coeff k * y ^ k)) (Polynomial.support_nonempty.2 hg)
  by_contra w713276
  push Not at w713276
  have hlt : ∀ k ∈ g.support.erase k₀,
      O.valuation (g.coeff k * y ^ k) < O.valuation (g.coeff k₀ * y ^ k₀) := by
    intro k hk
    obtain ⟨hne', hk⟩ := Finset.mem_erase.1 hk
    refine lt_of_le_of_ne (hmax k hk) ?_
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (w713276 k₀ hk₀ k hk h).symm
    · exact w713276 k hk k₀ hk₀ h
  have hpos : O.valuation (g.coeff k₀ * y ^ k₀) ≠ 0 :=
    (Valuation.ne_zero_iff _).2
      (mul_ne_zero (Polynomial.mem_support_iff.1 hk₀) (pow_ne_zero _ hy))
  have hsum : g.coeff k₀ * y ^ k₀ + ∑ k ∈ g.support.erase k₀, g.coeff k * y ^ k = 0 := by
    rw [Finset.add_sum_erase _ (fun k => g.coeff k * y ^ k) hk₀, ← w432456,
      Polynomial.eval_eq_sum, Polynomial.sum_def]
  have w220781 := Valuation.map_sum_lt _ hpos hlt
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at hpos
  rw [eq_neg_of_add_eq_zero_left hsum, Valuation.map_neg] at w220781
  exact lt_irrefl _ w220781

omit [CharZero Ω] in
private theorem w658108 (𝒲 : v413650 O n) {y ci w391106 : Ω} {i j : ℕ} (hy : y ≠ 0)
    (hi : ci ∈ 𝒲.H) (hj : w391106 ∈ 𝒲.H) (hji : j < i) (w660186 : i ≤ n)
    (heq : O.valuation (ci * y ^ i) = O.valuation (w391106 * y ^ j)) : y ∈ 𝒲.H := by
  have w995962 := w138763 𝒲 hj
  have w260678 := w138763 𝒲 hi
  have hsplit : y ^ i = y ^ (i - j) * y ^ j := by rw [← pow_add, Nat.sub_add_cancel hji.le]
  have hu : O.valuation (y ^ (i - j) * ci / w391106) = 1 := by
    have w713276 : O.valuation (w391106 * y ^ j) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero w995962 (pow_ne_zero _ hy))
    have h1 : y ^ (i - j) * ci / w391106 * (w391106 * y ^ j) = ci * y ^ i := by
      rw [hsplit]
      field_simp
    have h2 := congrArg O.valuation h1
    rw [map_mul, heq] at h2
    exact mul_right_cancel₀ w713276 (h2.trans (one_mul _).symm)
  obtain ⟨huH, -⟩ := 𝒲.unit _ hu
  have w462571 : y ^ (i - j) ∈ 𝒲.H := by
    have h5 : y ^ (i - j) = y ^ (i - j) * ci / w391106 * (w391106 * ci⁻¹) := by field_simp
    rw [h5]
    exact (𝒲.mul _ huH _ (𝒲.mul _ hj _ (𝒲.inv _ hi)).1).1
  exact 𝒲.root y (i - j) (Nat.sub_pos_of_lt hji) ((Nat.sub_le _ _).trans w660186) w462571

omit [CharZero Ω] in
private theorem w414807 (𝒲 : v413650 O n) (g : Polynomial Ω) (y : Ω) (hg : g ≠ 0)
    (w795580 : g.natDegree ≤ n) (w639332 : ∀ k, g.coeff k = 0 ∨ g.coeff k ∈ 𝒲.H)
    (w432456 : g.eval y = 0) : y = 0 ∨ y ∈ 𝒲.H := by
  by_cases hy : y = 0
  · exact Or.inl hy
  right
  obtain ⟨i, hi, j, hj, hji, heq⟩ := w804655 (O := O) hg hy w432456
  have mem : ∀ k ∈ g.support, g.coeff k ∈ 𝒲.H :=
    fun k hk => (w639332 k).resolve_left (Polynomial.mem_support_iff.1 hk)
  exact w658108 𝒲 hy (mem i hi) (mem j hj) hji
    ((Polynomial.le_natDegree_of_mem_supp i hi).trans w795580) heq

theorem w141497 : w643112 := by
  intro Ω _ _ O n 𝒲 D
  exact ⟨fun y y' hy hy' => ⟨w479434 𝒲 D hy hy', w244725 𝒲 D hy,
      fun hs hle => w920214 𝒲 D hy hy' hs hle⟩,
    w995952 𝒲 D, w771550 𝒲 D, w414807 𝒲⟩

end w439130.V.w121505
