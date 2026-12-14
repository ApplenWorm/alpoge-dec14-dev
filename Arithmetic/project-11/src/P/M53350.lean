import P.M77875

section

noncomputable section

namespace w403962.w759676.w945755
open w403962.w759676 MvPolynomial

section House

variable {X s : ℕ}

private theorem w114063 (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
  have : (2 : ℝ) ≤ X := by exact_mod_cast hX
  nlinarith

theorem w403454 (hX : 2 ≤ X) (b : ℕ) : v489348 X b (0 : w658516 s) := by
  intro χ r hr _
  rw [map_zero, norm_zero]
  exact pow_nonneg (by linarith [w114063 hX hr]) b

theorem w127020 (hX : 2 ≤ X) (b : ℕ) : v489348 X b (1 : w658516 s) := by
  intro χ r hr _
  rw [map_one, norm_one]
  exact one_le_pow₀ (by linarith [w114063 hX hr])

theorem w544920 (hX : 2 ≤ X) (n : ℕ) : v489348 X n (n : w658516 s) := by
  intro χ r hr _
  rw [map_natCast, Complex.norm_natCast]
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (w114063 hX hr) n

theorem v555593 {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : v489348 X b (c : w658516 s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have hc' : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have w120835 : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using w120835
  exact hc'.trans <|
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b

variable (hH : w287648) (hX : 2 ≤ X)
include hH hX

theorem w622312 {a b : ℕ} {y : w658516 s} (h : v489348 X a y) (hab : a ≤ b) : v489348 X b y :=
  (hH s X a b y y hX).1 h hab

theorem w517661 {b : ℕ} {y : w658516 s} (h : v489348 X b y) : v489348 X b (-y) :=
  (hH s X b b y y hX).2.1 h

theorem w752378 {a b : ℕ} {y y' : w658516 s} (h : v489348 X a y) (h' : v489348 X b y') :
    v489348 X (max a b + 1) (y + y') :=
  (hH s X a b y y' hX).2.2.1 h h'

theorem w266276 {a b : ℕ} {y y' : w658516 s} (h : v489348 X a y) (h' : v489348 X b y') :
    v489348 X (a + b) (y * y') :=
  (hH s X a b y y' hX).2.2.2.1 h h'

theorem w789425 {b : ℕ} {P : w222586 s} (h : v721114 X b P) : v489348 X b (v671116 P) :=
  (hH s X 0 b 0 0 hX).2.2.2.2.1 P h

theorem v246557 {b : ℕ} {y : w658516 s} (h : v489348 X b y) (k : ℕ) : v489348 X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using w127020 (s := s) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact w266276 hH hX ih h

theorem w785008 {ι : Type*} (t : Finset ι) (g : ι → w658516 s) {a : ℕ}
    (h : ∀ i ∈ t, v489348 X a (g i)) : v489348 X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w403454 (s := s) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    refine w622312 hH hX (w752378 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_
    rw [Nat.succ_mul]
    omega

end House

section Fraction

variable {X s : ℕ} {K : w246491 s}

theorem w351639 (hX : 2 ≤ X) {b : ℕ} (y : w658516 s) (hy : (y : w384117 s) ∈ K)
    (h : v489348 X b y) :
    w046834 X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, w127020 hX b, one_ne_zero, by simp⟩

theorem w132602 (hX : 2 ≤ X) (b : ℕ) : w046834 X b (0 : K) :=
  ⟨0, 1, by simp, by simp, w403454 hX b, w127020 hX b, one_ne_zero, by simp⟩

theorem w731671 (hX : 2 ≤ X) (b : ℕ) : w046834 X b (1 : K) :=
  ⟨1, 1, by simp, by simp, w127020 hX b, w127020 hX b, one_ne_zero, by simp⟩

theorem w915828 (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : w046834 X b (c : K) :=
  ⟨c, 1, by simp, by simp, v555593 c hc, w127020 hX b, one_ne_zero, by simp⟩

variable (hH : w287648) (hX : 2 ≤ X)
include hH hX

theorem w785669 {a b : ℕ} {f : K} (h : w046834 X a f) (hab : a ≤ b) : w046834 X b f :=
  let ⟨y, z, hy, hz, w157985, w787437, w333658, he⟩ := h
  ⟨y, z, hy, hz, w622312 hH hX w157985 hab, w622312 hH hX w787437 hab, w333658, he⟩

theorem w421740 {b : ℕ} {f : K} (h : w046834 X b f) : w046834 X b (-f) := by
  obtain ⟨y, z, hy, hz, w157985, w787437, w333658, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, w517661 hH hX w157985, w787437, w333658, ?_⟩
  push_cast
  linear_combination -he

theorem w617141 {a c : ℕ} {f g : K} (h : w046834 X a f) (h' : w046834 X c g) :
    w046834 X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, w157985, w787437, w333658, he⟩ := h
  obtain ⟨y', z', hy', hz', w085387, w215855, w353545, w681963⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    w266276 hH hX w157985 w085387, w266276 hH hX w787437 w215855, mul_ne_zero w333658 w353545, ?_⟩
  push_cast
  linear_combination ((g : w384117 s) * z') * he + (y : w384117 s) * w681963

theorem w798258 {a c : ℕ} {f g : K} (h : w046834 X a f) (h' : w046834 X c g) :
    w046834 X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, w157985, w787437, w333658, he⟩ := h
  obtain ⟨y', z', hy', hz', w085387, w215855, w353545, w681963⟩ := h'
  have hnum := w752378 hH hX (w266276 hH hX w157985 w215855) (w266276 hH hX w787437 w085387)
  rw [max_self] at hnum
  refine ⟨y * z' + z * y', z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hz hy'),
    by simpa using K.mul_mem hz hz', hnum, w622312 hH hX (w266276 hH hX w787437 w215855) (by omega),
    mul_ne_zero w333658 w353545, ?_⟩
  push_cast
  linear_combination (z' : w384117 s) * he + (z : w384117 s) * w681963

omit hH in
theorem w742044 {b : ℕ} {f : K} (h : w046834 X b f) : w046834 X b f⁻¹ := by
  obtain rfl | hf := eq_or_ne f 0
  · simpa using w132602 hX b
  obtain ⟨y, z, hy, hz, w157985, w787437, w333658, he⟩ := h
  have hf' : (f : w384117 s) ≠ 0 := by simpa using hf
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp [hf, w333658] at he
  refine ⟨z, y, hz, hy, w787437, w157985, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, inv_mul_cancel_left₀ hf']

theorem w302695 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, w046834 X a (g i)) :
    w046834 X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w132602 (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact w785669 hH hX (w798258 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (le_of_eq (by ring))

theorem w572320 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, w046834 X a (g i)) :
    w046834 X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w731671 (K := K) hX 0
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.succ_mul, add_comm]
    exact w617141 hH hX (h j (t.mem_insert_self j))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w452915 {a : ℕ} {f : K} (h : w046834 X a f) (k : ℕ) : w046834 X (k * a) (f ^ k) := by
  induction k with
  | zero => simpa using w731671 (K := K) hX 0
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact w617141 hH hX ih h

theorem w726728 {a : ℕ} {f : K} (h : w046834 X a f) (u : ℤˣ) : w046834 X a (u • f) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using w421740 hH hX h

end Fraction

end w403962.w759676.w945755
