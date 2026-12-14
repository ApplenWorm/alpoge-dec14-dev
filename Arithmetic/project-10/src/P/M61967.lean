module
public import P.M44687

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355.w549963
open w439130.w966260.w930355 MvPolynomial

section House
variable {X s : ℕ}

theorem w114063 (hX : 2 ≤ X) {r : ℝ} (hr : 1 ≤ r) : (2 : ℝ) ≤ X * r := by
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
  calc (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    _ ≤ (X * r) ^ n := pow_le_pow_left₀ (by norm_num) (w114063 hX hr) n

theorem v555593 {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : v489348 X b (c : w658516 s) := by
  intro χ r hr _
  rw [map_intCast, Complex.norm_intCast]
  have h1 : |(c : ℝ)| ≤ (X : ℝ) ^ b := by
    have : ((c.natAbs : ℕ) : ℝ) ≤ ((X ^ b : ℕ) : ℝ) := by exact_mod_cast hc
    simpa [Nat.cast_natAbs, Int.cast_abs] using this
  exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_right (Nat.cast_nonneg _) hr) b)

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

theorem w785008 {ι : Type*} (t : Finset ι) (g : ι → w658516 s) {a : ℕ} (h : ∀ i ∈ t, v489348 X a (g i)) :
    v489348 X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w403454 (s := s) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := w752378 hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact w622312 hH hX this (by rw [Nat.succ_mul]; omega)

end House

section Fraction
variable {X s : ℕ} {K : w246491 s}

theorem w351639 (hX : 2 ≤ X) {b : ℕ} (y : w658516 s) (hy : (y : w384117 s) ∈ K) (h : v489348 X b y) :
    w046834 X b (⟨y, hy⟩ : K) :=
  ⟨y, 1, hy, by simp, h, w127020 hX b, one_ne_zero, by simp⟩

theorem w132602 (hX : 2 ≤ X) (b : ℕ) : w046834 X b (0 : K) :=
  ⟨0, 1, by simp, by simp, w403454 hX b, w127020 hX b, one_ne_zero,
    by simp⟩

theorem w731671 (hX : 2 ≤ X) (b : ℕ) : w046834 X b (1 : K) :=
  ⟨1, 1, by simp, by simp, w127020 hX b, w127020 hX b, one_ne_zero,
    by simp⟩

theorem w915828 (hX : 2 ≤ X) {b : ℕ} (c : ℤ) (hc : c.natAbs ≤ X ^ b) : w046834 X b (c : K) :=
  ⟨(c : w658516 s), 1, by simp, by simp, v555593 c hc,
    w127020 hX b, one_ne_zero, by simp⟩

variable (hH : w287648) (hX : 2 ≤ X)
include hH hX

theorem w785669 {a b : ℕ} {f : K} (h : w046834 X a f) (hab : a ≤ b) : w046834 X b f := by
  obtain ⟨y, z, hy, hz, w157985, w787437, w333658, he⟩ := h
  exact ⟨y, z, hy, hz, w622312 hH hX w157985 hab, w622312 hH hX w787437 hab, w333658, he⟩

theorem w421740 {b : ℕ} {f : K} (h : w046834 X b f) : w046834 X b (-f) := by
  obtain ⟨y, z, hy, hz, w157985, w787437, w333658, he⟩ := h
  refine ⟨-y, z, by simpa using K.neg_mem hy, hz, w517661 hH hX w157985, w787437, w333658, ?_⟩
  push_cast
  linear_combination -he

theorem w617141 {a c : ℕ} {f g : K} (h : w046834 X a f) (h' : w046834 X c g) : w046834 X (a + c) (f * g) := by
  obtain ⟨y, z, hy, hz, w157985, w787437, w333658, he⟩ := h
  obtain ⟨y', z', hy', hz', w085387, w215855, w353545, w681963⟩ := h'
  refine ⟨y * y', z * z', by simpa using K.mul_mem hy hy', by simpa using K.mul_mem hz hz',
    w266276 hH hX w157985 w085387, w266276 hH hX w787437 w215855, mul_ne_zero w333658 w353545, ?_⟩
  push_cast
  linear_combination ((g : w384117 s) * (z' : w384117 s)) * he + (y : w384117 s) * w681963

theorem w798258 {a c : ℕ} {f g : K} (h : w046834 X a f) (h' : w046834 X c g) : w046834 X (a + c + 1) (f + g) := by
  obtain ⟨y, z, hy, hz, w157985, w787437, w333658, he⟩ := h
  obtain ⟨y', z', hy', hz', w085387, w215855, w353545, w681963⟩ := h'
  have h1 : v489348 X (a + c) (y * z') := w266276 hH hX w157985 w215855
  have h2 : v489348 X (a + c) (y' * z) := by rw [add_comm]; exact w266276 hH hX w085387 w787437
  have h3 := w752378 hH hX h1 h2
  rw [max_self] at h3
  refine ⟨y * z' + y' * z, z * z', by simpa using K.add_mem (K.mul_mem hy hz') (K.mul_mem hy' hz),
    by simpa using K.mul_mem hz hz', h3, w622312 hH hX (w266276 hH hX w787437 w215855) (by omega),
    mul_ne_zero w333658 w353545, ?_⟩
  push_cast
  linear_combination (z' : w384117 s) * he + (z : w384117 s) * w681963

omit hH in
theorem w742044 {b : ℕ} {f : K} (h : w046834 X b f) : w046834 X b f⁻¹ := by
  by_cases hf : f = 0
  · rw [hf, inv_zero]; exact w132602 hX b
  obtain ⟨y, z, hy, hz, w157985, w787437, w333658, he⟩ := h
  have hf' : (f : w384117 s) ≠ 0 := by simpa using hf
  have hz' : (z : w384117 s) ≠ 0 := by simpa using w333658
  have hy0 : y ≠ 0 := by
    intro hy0
    rw [hy0] at he
    simp only [ZeroMemClass.coe_zero] at he
    exact mul_ne_zero hf' hz' he
  refine ⟨z, y, hz, hy, w787437, w157985, hy0, ?_⟩
  rw [← he, IntermediateField.coe_inv, ← mul_assoc, inv_mul_cancel₀ hf', one_mul]

theorem w302695 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, w046834 X a (g i)) :
    w046834 X (t.card * (a + 1)) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w132602 (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have := w798258 hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact w785669 hH hX this (le_of_eq (by ring))

theorem w572320 {ι : Type*} (t : Finset ι) (g : ι → K) {a : ℕ} (h : ∀ i ∈ t, w046834 X a (g i)) :
    w046834 X (t.card * a) (∏ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w731671 (K := K) hX 0
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := w617141 hH hX (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact w785669 hH hX this (le_of_eq (by ring))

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

section Deriv
variable {s : ℕ}

abbrev w915364 (K : w246491 s) : w222586 s →+* K :=
  (algebraMap (w932981 s) K).comp (algebraMap (w222586 s) (w932981 s))

theorem w738380 (K : w246491 s) (c : w222586 s) :
    ((w915364 K c : K) : w384117 s) = ((v671116 c : w658516 s) : w384117 s) := rfl

theorem w213863 (w784561 : v389074) {K : w246491 s} (𝒟 : w297992 K) (i : Fin s) (c : w222586 s) :
    𝒟.D i (w915364 K c) = w915364 K (pderiv i c) := by
  have hψ : ∀ c : w222586 s, aeval (w577011 K) c = w915364 K c := by
    intro c
    have : (aeval (w577011 K) : w222586 s →ₐ[ℤ] K).toRingHom = w915364 K := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
      · exact RingHom.congr_fun
          (RingHom.ext_int ((aeval (w577011 K) : w222586 s →ₐ[ℤ] K).toRingHom.comp C) ((w915364 K).comp C)) r
      · show aeval (w577011 K) (MvPolynomial.X j) = w915364 K (MvPolynomial.X j)
        rw [aeval_X]
        rfl
    exact RingHom.congr_fun this c
  rw [← hψ, ← hψ, w784561 K (Fin s) (𝒟.D i) (w577011 K) c]
  simp [𝒟.coord]

def w597708 (N b s : ℕ) : ℕ := (N + 1) * (2 * ((s + 1) * (N * b + N)) + N * b + N + 1)

theorem w958753 (hH : w287648) (hS : w689631) (hM : w999631) (w784561 : v389074)
    {X b N : ℕ} (hX : 2 ≤ X) {K : w246491 s} [FiniteDimensional (w932981 s) K] (𝒟 : w297992 K) (i : Fin s)
    (hN : Module.finrank (w932981 s) K ≤ N) (y : w658516 s) (hy : (y : w384117 s) ∈ K) (w157985 : v489348 X b y) :
    w046834 X (w597708 N b s) (𝒟.D i ⟨y, hy⟩) := by
  classical
  obtain ⟨w387345, w795580, -⟩ := hM X b N s K y hy hX hN w157985
  obtain ⟨m, hm⟩ : ∃ m, m = minpoly (w222586 s) y := ⟨_, rfl⟩
  rw [← hm] at w387345 w795580
  obtain ⟨n, hn⟩ : ∃ n, n = m.natDegree := ⟨_, rfl⟩
  rw [← hn] at w795580
  obtain ⟨e, he⟩ : ∃ e, e = (s + 1) * (N * b + N) := ⟨_, rfl⟩
  rw [← he] at w387345
  obtain ⟨Y, w776505⟩ : ∃ Y : K, (Y : w384117 s) = y := ⟨⟨y, hy⟩, rfl⟩
  have w107729 : (⟨y, hy⟩ : K) = Y := Subtype.ext w776505.symm
  rw [w107729]
  have hv1 : ∀ c : w222586 s, K.val (w915364 K c) = (w658516 s).val (v671116 c) := fun _ => rfl
  have w291978 : K.val Y = (w658516 s).val y := w776505
  have hint : IsIntegral (w222586 s) y := integralClosure.isIntegral y
  have w432456 : Polynomial.aeval y m = 0 := hm ▸ minpoly.aeval (w222586 s) y
  have hnpos : n ≠ 0 := by rw [hn, hm]; exact (minpoly.natDegree_pos hint).ne'
  have w197245 : Polynomial.aeval y (Polynomial.derivative m) ≠ 0 := by
    have w228820 : IsIntegral (w222586 s) (y : w384117 s) := y.2
    have hF := minpoly.isIntegrallyClosed_eq_field_fractions' (w932981 s) w228820
    have heq : minpoly (w222586 s) (y : w384117 s) = m := by
      rw [hm]; exact minpoly.algebraMap_eq Subtype.val_injective y
    have hsep : (minpoly (w932981 s) (y : w384117 s)).Separable :=
      (minpoly.irreducible w228820.tower_top).separable
    have w713276 := hsep.aeval_derivative_ne_zero (minpoly.aeval (w932981 s) (y : w384117 s))
    rw [hF, heq, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at w713276
    intro h0
    apply w713276
    have := Polynomial.aeval_algebraMap_apply (w384117 s) y (Polynomial.derivative m)
    rw [h0, map_zero] at this
    exact this
  have w022392 : ∑ k ∈ Finset.range (n + 1), w915364 K (m.coeff k) * Y ^ k = 0 := by
    apply Subtype.ext
    show K.val _ = K.val 0
    have h := congrArg (w658516 s).val w432456
    rw [Polynomial.aeval_eq_sum_range, ← hn] at h
    simp only [Algebra.smul_def, map_sum, map_mul, map_pow, map_zero] at h ⊢
    simp only [hv1, w291978]
    exact h
  have hD : 𝒟.D i (∑ k ∈ Finset.range (n + 1), w915364 K (m.coeff k) * Y ^ k) =
      (∑ k ∈ Finset.range (n + 1), w915364 K (m.coeff k) * ((k : K) * Y ^ (k - 1))) * 𝒟.D i Y +
        ∑ k ∈ Finset.range (n + 1), Y ^ k * w915364 K (pderiv i (m.coeff k)) := by
    rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, w213863 w784561]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  rw [w022392, map_zero] at hD
  have w666939 : Polynomial.aeval y (Polynomial.derivative m) =
      ∑ k ∈ Finset.range n, v671116 (m.coeff (k + 1)) * ((k + 1 : ℕ) : w658516 s) * y ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (n := n)
      (by rw [hn]; exact Polynomial.natDegree_derivative_lt (hn ▸ hnpos))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_derivative, Algebra.smul_def, map_mul, map_add (algebraMap (w222586 s) (w658516 s)),
      map_natCast (algebraMap (w222586 s) (w658516 s)), map_one (algebraMap (w222586 s) (w658516 s)), Nat.cast_succ]
  have hA : (w658516 s).val (Polynomial.aeval y (Polynomial.derivative m)) =
      K.val (∑ k ∈ Finset.range (n + 1), w915364 K (m.coeff k) * ((k : K) * Y ^ (k - 1))) := by
    rw [w666939, Finset.sum_range_succ']
    simp only [map_sum, map_mul, map_pow, map_natCast, Nat.cast_zero, zero_mul, mul_zero, add_zero,
      Nat.add_sub_cancel, hv1, w291978]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  obtain ⟨B, hB⟩ : ∃ B : w658516 s, B = ∑ k ∈ Finset.range (n + 1), v671116 (pderiv i (m.coeff k)) * y ^ k :=
    ⟨_, rfl⟩
  have hBc : (w658516 s).val B = K.val (∑ k ∈ Finset.range (n + 1), Y ^ k * w915364 K (pderiv i (m.coeff k))) := by
    rw [hB]
    simp only [map_sum, map_mul, map_pow, hv1, w291978]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hk : ∀ k ∈ Finset.range (n + 1), k ≤ N := fun k hk => by
    have := Finset.mem_range.mp hk; omega
  have w184933 : v489348 X (w597708 N b s) (Polynomial.aeval y (Polynomial.derivative m)) := by
    rw [w666939]
    have w220495 : ∀ k ∈ Finset.range n,
        v489348 X (e + N + N * b) (v671116 (m.coeff (k + 1)) * ((k + 1 : ℕ) : w658516 s) * y ^ k) := by
      intro k w999132
      have w844260 : k + 1 ≤ N := by have := Finset.mem_range.mp w999132; omega
      have h1 := w789425 hH hX (w387345.2 (k + 1))
      have h2 : v489348 X N ((k + 1 : ℕ) : w658516 s) := w622312 hH hX (w544920 hX (k + 1)) w844260
      have h3 : v489348 X (N * b) (y ^ k) :=
        w622312 hH hX (v246557 hH hX w157985 k) (Nat.mul_le_mul_right b (by omega))
      exact w266276 hH hX (w266276 hH hX h1 h2) h3
    have := w785008 hH hX _ _ w220495
    refine w622312 hH hX this ?_
    rw [Finset.card_range, w597708, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  have w689696 : v489348 X (w597708 N b s) (-B) := by
    refine w517661 hH hX ?_
    rw [hB]
    have w220495 : ∀ k ∈ Finset.range (n + 1),
        v489348 X (2 * e + N * b) (v671116 (pderiv i (m.coeff k)) * y ^ k) := by
      intro k w999132
      have h1 := w789425 hH hX ((hS (Fin s) X e e (m.coeff k) (m.coeff k) hX).2.2.2.2.1 i (w387345.2 k))
      have h3 : v489348 X (N * b) (y ^ k) :=
        w622312 hH hX (v246557 hH hX w157985 k) (Nat.mul_le_mul_right b (hk k w999132))
      exact w266276 hH hX h1 h3
    have := w785008 hH hX _ _ w220495
    refine w622312 hH hX this ?_
    rw [Finset.card_range, w597708, ← he]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨-B, Polynomial.aeval y (Polynomial.derivative m), ?_, ?_, w689696, w184933, w197245, ?_⟩
  · show (w658516 s).val (-B) ∈ K
    rw [map_neg, hBc]; exact K.neg_mem (Subtype.prop _)
  · show (w658516 s).val _ ∈ K
    rw [hA]; exact Subtype.prop _
  · show K.val (𝒟.D i Y) * (w658516 s).val _ = (w658516 s).val (-B)
    rw [hA, map_neg, hBc, ← map_mul, ← map_neg]
    exact congrArg K.val (by linear_combination -hD)

def w589994 (b : ℕ) : ℕ := 4 * b + 2 * w597708 b b b + 1

theorem w448724 (hH : w287648) (hS : w689631) (hM : w999631) (w784561 : v389074)
    {X b : ℕ} (hX : 2 ≤ X) {K : w246491 s} [FiniteDimensional (w932981 s) K] (𝒟 : w297992 K) (i : Fin s)
    (hs : s ≤ b) (hK : Module.finrank (w932981 s) K ≤ b) {f : K} (h : w046834 X b f) :
    w046834 X (w589994 b) (𝒟.D i f) := by
  obtain ⟨y, z, hy, hz, w157985, w787437, w333658, he⟩ := h
  have hz' : (z : w384117 s) ≠ 0 := by simpa using w333658
  have hf : f = ⟨y, hy⟩ * (⟨z, hz⟩ : K)⁻¹ := by
    apply Subtype.ext
    simp only [IntermediateField.coe_mul, IntermediateField.coe_inv]
    show (f : w384117 s) = (y : w384117 s) * (z : w384117 s)⁻¹
    rw [eq_mul_inv_iff_mul_eq₀ hz', he]
  have hY := w351639 (K := K) hX y hy w157985
  have w222497 := w742044 hX (w351639 (K := K) hX z hz w787437)
  have w060523 := w958753 hH hS hM w784561 hX 𝒟 i hK y hy w157985
  have w733793 := w958753 hH hS hM w784561 hX 𝒟 i hK z hz w787437
  rw [hf, Derivation.leibniz, Derivation.leibniz_inv]
  simp only [smul_eq_mul]
  have t1 := w617141 hH hX hY (w617141 hH hX (w421740 hH hX (w452915 hH hX w222497 2)) w733793)
  have t2 := w617141 hH hX w222497 w060523
  refine w785669 hH hX (w798258 hH hX t1 t2) ?_
  have : w597708 b b s ≤ w597708 b b b := by unfold w597708; gcongr
  rw [w589994]
  omega

end Deriv

section w817985
variable {s : ℕ}

def w494040 (b : ℕ) : ℕ := b.factorial * (b * w589994 b + 1)

theorem w730624 (hH : w287648) (hS : w689631) (hM : w999631) (w784561 : v389074)
    {X b : ℕ} (hX : 2 ≤ X) {K : w246491 s} [FiniteDimensional (w932981 s) K] (𝒟 : w297992 K)
    (hs : s ≤ b) (hK : Module.finrank (w932981 s) K ≤ b) (v : Fin s → K) (w573381 : ∀ a, w046834 X b (v a)) :
    w046834 X (w494040 b) (𝒟.det v) := by
  classical
  rw [w297992.det, Matrix.det_apply]
  have w220495 : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin s))),
      w046834 X (b * w589994 b) (Equiv.Perm.sign σ • ∏ i, (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i) := by
    intro σ _
    refine w726728 hH hX ?_ _
    have := w572320 hH hX Finset.univ (fun i => (Matrix.of fun a i => 𝒟.D i (v a)) (σ i) i)
      (a := w589994 b) (fun i _ => by simpa using w448724 hH hS hM w784561 hX 𝒟 i hs hK (w573381 (σ i)))
    refine w785669 hH hX this ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hs
  have := w302695 hH hX _ _ w220495
  refine w785669 hH hX this ?_
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, w494040]
  exact Nat.mul_le_mul (Nat.factorial_le hs) le_rfl

def w802950 (b : ℕ) : ℕ := (b + 1) ^ b * (b + b * (b * b) + 1)

theorem w825983 (hH : w287648) {X b : ℕ} (hX : 2 ≤ X) {K : w246491 s} {ι : Type} [Fintype ι]
    (v : ι → K) (P : MvPolynomial ι ℤ) (hι : Fintype.card ι ≤ b) (w573381 : ∀ i, w046834 X b (v i))
    (hP : v721114 X b P) : w046834 X (w802950 b) (aeval v P) := by
  classical
  rw [aeval_def, eval₂_eq']
  have w795580 : ∀ d ∈ P.support, ∀ i, d i ≤ b := fun d hd i =>
    ((monomial_le_degreeOf i hd).trans (degreeOf_le_totalDegree P i)).trans hP.1
  have hcard : P.support.card ≤ (b + 1) ^ b := by
    calc P.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (b + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun d => ⇑d) ?_ ?_
          · intro d hd
            exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (w795580 d hd i))
          · intro d _ d' _ h
            exact DFunLike.coe_injective h
      _ = (b + 1) ^ Fintype.card ι := by simp
      _ ≤ (b + 1) ^ b := Nat.pow_le_pow_right (Nat.succ_pos b) hι
  have w220495 : ∀ d ∈ P.support,
      w046834 X (b + b * (b * b)) (algebraMap ℤ K (P.coeff d) * ∏ i, v i ^ d i) := by
    intro d hd
    have hc : w046834 X b (algebraMap ℤ K (P.coeff d)) := by
      rw [eq_intCast]
      refine w915828 hX _ (le_trans ?_ hP.2)
      exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd
    have hm : w046834 X (b * (b * b)) (∏ i, v i ^ d i) := by
      have := w572320 hH hX Finset.univ (fun i => v i ^ d i) (a := b * b)
        (fun i _ => w785669 hH hX (w452915 hH hX (w573381 i) (d i)) (Nat.mul_le_mul_right b (w795580 d hd i)))
      refine w785669 hH hX this ?_
      rw [Finset.card_univ]
      exact Nat.mul_le_mul_right _ hι
    exact w617141 hH hX hc hm
  have := w302695 hH hX _ _ w220495
  refine w785669 hH hX this ?_
  rw [w802950]
  exact Nat.mul_le_mul hcard le_rfl

def w017038 (b : ℕ) : ℕ := w589994 b + w494040 b + w802950 b

end w817985

end w439130.w966260.w930355.w549963

namespace w439130.w966260.w930355

theorem w855625 : w792302 := by
  intro hS hH hM w784561
  refine ⟨w549963.w017038, fun G _ hG => ?_⟩
  intro X b s K _ 𝒟 hX hs hK
  have hle : ∀ {c : ℕ}, c ≤ w549963.w017038 b → c ≤ G b := fun h => h.trans (hG b)
  refine ⟨fun f hf => ⟨w549963.w742044 hX hf, fun i => ?_⟩, fun v w573381 => ?_, fun ι _ v P hι w573381 hP => ?_⟩
  · exact w549963.w785669 hH hX (w549963.w448724 hH hS hM w784561 hX 𝒟 i hs hK hf)
      (hle (by unfold w549963.w017038; omega))
  · exact w549963.w785669 hH hX (w549963.w730624 hH hS hM w784561 hX 𝒟 hs hK v w573381)
      (hle (by unfold w549963.w017038; omega))
  · exact w549963.w785669 hH hX (w549963.w825983 hH hX v P hι w573381 hP)
      (hle (by unfold w549963.w017038; omega))

end w439130.w966260.w930355
