import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w639873

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w968866 {x : Γ} (hx : x ≠ 0) : x = mk (w553964 x) (-w875373 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, w553964, w875373, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem w177997 {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, w968866 hx⟩

theorem w857264 (r : ℝ) (n : ℤ) : w553964 (mk r n) = r := by
  simp [w553964, mk]

theorem w318744 (r : ℝ) (n : ℤ) : w875373 (mk r n) = -n := by
  simp [w875373, mk]

theorem v104093 {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem v769813 : (1 : Γ) = mk 0 0 := rfl

theorem w982526 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ w553964 x < w553964 y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := w177997 hx
    obtain ⟨r', n', rfl⟩ := w177997 hy
    simp only [w857264] at h
    exact v104093.mpr (Or.inl h)

theorem w805300 {x : Γ} (hx : x ≠ 0) (h0 : w875373 x = 0) (h : x < 1) : w553964 x < 0 := by
  obtain ⟨r, n, rfl⟩ := w177997 hx
  simp only [w318744] at h0
  have : n = 0 := by omega
  subst this
  rw [v769813, v104093] at h
  simp only [w857264]
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w732414 (S : v895175 2 K F D) {g : F} (hg : S.w579066 g < 1) (d : S.Dir) : S.w d g < 1 := by
  by_cases h0 : g = 0
  · simp [h0]
  have w713276 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hl := w805300 w713276 (S.w342915 g) hg
  refine w982526 one_ne_zero (Or.inr ?_)
  rw [S.size d g, v769813, w857264]
  exact hl

omit [Field F] in
theorem w055391 (a : Fin 4 → F) : w023256 (w023256 a) = a := by
  funext i; fin_cases i <;> rfl

omit [Field F] in
theorem w084540 (s : Bool) (a : Fin 4 → F) : v992182 s (w023256 a) = v992182 (!s) a := by
  cases s <;> simp [v992182, w055391]

theorem w146908 (w : Valuation F Γ) (a : Fin 4 → F) : n746359 w (w023256 a) = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (w023256 a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (w023256 a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (w023256 a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (w023256 a i)) (Finset.mem_univ 1)

def w169351 (i : Fin 4) : Fin 4 := ![2, 3, 0, 1] i

theorem w441810 (a : Fin 4 → F) (i j : Fin 4) : v132842 D (w023256 a) i j = v132842 D a (w169351 i) (w169351 j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem w304026 (w : Valuation F Γ) (a : Fin 4 → F) : f670928 D w (w023256 a) = f670928 D w a := by
  unfold f670928
  rw [w146908]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [w441810]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
      (Finset.mem_univ (w169351 q.1, w169351 q.2))
  · refine Finset.sup_le fun q _ => ?_
    have : v132842 D a q.1 q.2 = v132842 D (w023256 a) (w169351 q.1) (w169351 q.2) := by
      rw [w441810]; obtain ⟨i, j⟩ := q; fin_cases i <;> fin_cases j <;> rfl
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D (w023256 a) q.1 q.2))
      (Finset.mem_univ (w169351 q.1, w169351 q.2))

theorem w804129 (w : Valuation F Γ) (a : Fin 4 → F) : v081207 w (w023256 a) = v081207 w a := by
  show min (max (w (a 2)) (w (a 3))) (max (w (a 0)) (w (a 1))) / n746359 w (w023256 a) = _
  rw [w146908, min_comm]; rfl

theorem w858483 (w : Valuation F Γ) (a : Fin 4 → F) : o153732 D w (w023256 a) = o153732 D w a := by
  show max (w (v132842 D a 2 3)) (w (v132842 D a 0 1)) / n746359 w (w023256 a) ^ 2 = _
  rw [w146908, max_comm]; rfl

theorem w030966 {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    v641011 (w023256 a) = v641011 a := by
  show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8
  linear_combination -h

theorem w547799 (w : Valuation F Γ) {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    o097893 w (w023256 a) = o097893 w a := by
  unfold o097893; rw [w030966 h, w146908]

theorem w389421 (a : Fin 4 → F) : lam D (w023256 a) = -lam D a := by
  show (a 1 * D (a 3) - a 3 * D (a 1)) / (a 3 * a 1) =
    -((a 3 * D (a 1) - a 1 * D (a 3)) / (a 1 * a 3))
  rw [mul_comm (a 3) (a 1)]; ring

theorem w696016 {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (h : v238800 D w δ a X) : v238800 D w δ (w023256 a) X := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨!s, ?_, ?_, ?_⟩ <;> rwa [w084540, Bool.not_not]

theorem w291804 {S : v895175 2 K F D} {a : Fin 4 → F} {L : Γ} (h : w783729 S a L) :
    w783729 S (w023256 a) L := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun d => ?_, fun e1 e2 => ?_⟩
  · rw [← h1]; simp only [v688224, w304026, w804129]
  · rw [← h2 d]; simp only [v688224, w304026, w804129]
  · obtain ⟨κ, hκ⟩ := h3 e2 e1
    refine ⟨-κ, ?_⟩
    have : lam D (w023256 a) - algebraMap K F (-κ) = -(lam D a - algebraMap K F κ) := by
      rw [w389421, map_neg]; ring
    rw [this, Valuation.map_neg, map_neg, Valuation.map_neg]
    exact hκ

theorem w508980 {w : Valuation F Γ} {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hb : o097893 w a ≠ v081207 w a ^ 8) :
    w (a 0) = w (a 1) := by
  by_contra w713276
  have w376869 : w (a 0 ^ 8) ≠ w (-(a 1 ^ 8)) := by
    rw [Valuation.map_neg, map_pow, map_pow]
    rcases lt_or_gt_of_ne w713276 with h | h
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne'
  have hmax : ∀ x y : Γ, max x y ^ 8 = max (x ^ 8) (y ^ 8) := by
    intro x y
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ zero_le h 8)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ zero_le h 8)]
  have hbe : w (v641011 a) = max (w (a 0)) (w (a 1)) ^ 8 := by
    show w (a 0 ^ 8 - a 1 ^ 8) = _
    rw [sub_eq_add_neg, Valuation.map_add_of_distinct_val _ w376869, Valuation.map_neg, map_pow,
      map_pow, hmax]
  have w729057 : w (v641011 a) ≤ max (w (a 2)) (w (a 3)) ^ 8 := by
    have : v641011 a = a 2 ^ 8 - a 3 ^ 8 := by unfold v641011; linear_combination heq
    rw [this, hmax]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow]
  have hle : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
    by_contra h
    push Not at h
    exact absurd (hbe ▸ w729057) (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))
  apply hb
  unfold o097893 v081207
  rw [hbe, min_eq_left hle, div_pow]

theorem w825091 {w : Valuation F Γ} {δ : F → F} (hap : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simpa using h

theorem v922937 {w : Valuation F Γ} {δ : F → F} (hap : v090508 2 w δ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hxy : w (x * y) ≠ 0 := by simp [hx, hy]
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hxy), map_mul]
  simpa using h

theorem w978337 {w : Valuation F Γ} {δ : F → F} (hap : v090508 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h1 := v922937 hap (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, div_one] at h1
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x⁻¹ / x⁻¹ - δ x / x) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (w825091 hap) h1)

theorem w637597 {w : Valuation F Γ} {δ : F → F} (hap : v090508 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) ≤ w 2 := by
  have h := v922937 hap hx hx
  rw [← sq] at h
  have e : δ (x ^ 2) / x ^ 2 - 2 * (δ x / x) = δ (x ^ 2) / x ^ 2 - δ x / x - δ x / x := by ring
  rwa [e]

theorem w921084 {w : Valuation F Γ} (hw : w 2 < 1) : w 4 ≤ w 2 ∧ w 8 ≤ w 2 := by
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
  refine ⟨h4, ?_⟩
  rw [show (8 : F) = 2 * 4 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le |>.trans h4

theorem w322648 {w : Valuation F Γ} {δ : F → F} (hap : v090508 2 w δ) (hw : w 2 < 1) {x : F}
    (hx : x ≠ 0) : w (δ (x ^ 8) / x ^ 8 - 8 * (δ x / x)) ≤ w 2 := by
  have A := w637597 hap (pow_ne_zero 4 hx)
  have B := w637597 hap (pow_ne_zero 2 hx)
  have C := w637597 hap hx
  rw [show (x ^ 4) ^ 2 = x ^ 8 by ring] at A
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring] at B
  have e : δ (x ^ 8) / x ^ 8 - 8 * (δ x / x) = (δ (x ^ 8) / x ^ 8 - 2 * (δ (x ^ 4) / x ^ 4)) +
      2 * (δ (x ^ 4) / x ^ 4 - 2 * (δ (x ^ 2) / x ^ 2)) +
      4 * (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A ?_) ?_
  · rw [map_mul]; exact (mul_le_of_le_one_left' hw.le).trans B
  · rw [map_mul]; exact (mul_le_of_le_one_left' ((w921084 hw).1.trans hw.le)).trans C

theorem w566860 {w : Valuation F Γ} {δ : F → F} (hap : v090508 2 w δ) (hw : w 2 < 1) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hu : h⁻¹ ≠ 0 := inv_ne_zero hh
  have A := v922937 hap hg (pow_ne_zero 8 hu)
  have B := w322648 hap hw hu
  have C := w978337 hap hh
  have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - 8 * (δ h⁻¹ / h⁻¹)) + 8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A B) ?_
  rw [map_mul]; exact (mul_le_of_le_one_left' ((w921084 hw).2.trans hw.le)).trans C

theorem w322228 [CharZero F] (δ : F → F) {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (w713276 : ∀ i, a i ≠ 0) (hb : v641011 a ≠ 0) :
    w163276 D δ (w023256 a) - w163276 D δ a =
      v641011 a * lam D a ^ 2 * (δ (v641011 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) /
        (v641011 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) - δ (v641011 a / a 3 ^ 8) / (v641011 a / a 3 ^ 8) +
        8 * (δ (a 1 / a 3) / (a 1 / a 3))) / (2 * a 1 ^ 4 * a 3 ^ 4) +
      -4 * (δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3)) * a 0 ^ 7 *
        v132842 D a 0 1 * v132842 D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) := by
  have h0 := w713276 0; have h1 := w713276 1; have h3 := w713276 3
  have e1 : a 3 / a 1 = (a 1 / a 3)⁻¹ := (inv_div _ _).symm
  have e2 : v641011 a / a 1 ^ 8 = v641011 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8 := by
    field_simp
  have hx : w163276 D δ (w023256 a) = v641011 a * -lam D a *
      symbol D δ (v641011 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) ((a 1 / a 3)⁻¹) /
        (2 * a 3 ^ 4 * a 1 ^ 4) := by
    rw [← w389421, ← e2, ← e1, ← w030966 heq]; rfl
  rw [hx]
  unfold w163276 symbol
  generalize δ (v641011 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) = u1
  generalize δ ((a 1 / a 3)⁻¹) = w780697
  generalize δ (v641011 a / a 3 ^ 8) = w991243
  generalize δ (a 1 / a 3) = u4
  have w694113 : v641011 a / a 3 ^ 8 * (a 3 / a 1) ^ 8 = v641011 a / a 1 ^ 8 := by field_simp
  rw [← e1, w694113]
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  unfold lam v132842 v641011 at *
  simp only [Derivation.leibniz_div, Derivation.leibniz_pow, map_sub, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem w265657 [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : v090508 2 w δ) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (w713276 : ∀ i, a i ≠ 0) (hbe : v641011 a ≠ 0) (hp : v132842 D a 0 1 ≠ 0) (w512847 : v238800 D w δ a X)
    (w254759 : w (a 0) = w (a 1)) (h23 : w (a 2) = w (a 3)) (hle : w (a 0) ≤ w (a 2))
    (hb : o097893 w a ≠ v081207 w a ^ 8) : w (w163276 D δ (w023256 a) - w163276 D δ a) < X := by
  have hwa : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (w713276 i)
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN : n746359 w a = w (a 2) := by
    unfold n746359
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact hle
      · show w (a 1) ≤ w (a 2); rw [← w254759]; exact hle
      · exact le_rfl
      · show w (a 3) ≤ w (a 2); rw [← h23]
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
  have w890153 : v081207 w a = w (a 0 / a 2) := by
    unfold v081207; rw [← w254759, ← h23, max_self, max_self, min_eq_left hle, hN, map_div₀]
  have hem : e721402 w a = w (a 0 / a 2) := by unfold e721402; rw [← w254759, max_self, hN, map_div₀]
  have w868604 : e721402 w (w023256 a) = 1 := by
    show max (w (a 2)) (w (a 3)) / n746359 w (w023256 a) = 1
    rw [w146908, hN, ← h23, max_self, div_self (hwa 2)]
  have hnb : o097893 w a = w (v641011 a / a 2 ^ 8) := by unfold o097893; rw [hN, map_div₀, map_pow]
  have hc0 : w (a 0 / a 2) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (hwa 0) (hwa 2)
  have w744702 : w (v641011 a / a 2 ^ 8) ≤ w (a 0 / a 2) ^ 8 := by
    simp only [map_div₀, map_pow, div_pow]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    show w (a 0 ^ 8 - a 1 ^ 8) ≤ _
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow, ← w254759, max_self]
  have hlt : w (v641011 a / a 2 ^ 8) < w (a 0 / a 2) ^ 8 :=
    lt_of_le_of_ne w744702 (by rw [← hnb, ← w890153]; exact hb)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (v132842 D a q.1 q.2))
  have hmax : ∀ i j, w (v132842 D a i j) ≤ w (v132842 D a q.1 q.2) := fun i j =>
    hq ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (i, j))
  have w683248 : w (v132842 D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp
  have hqw : w (v132842 D a q.1 q.2) ≠ 0 := fun h0 => w683248 (le_antisymm ((hmax 0 1).trans h0.le) zero_le)
  have w190203 : v132842 D a q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hqw
  have hep : f670928 D w a = w (v132842 D a q.1 q.2 / a 2 ^ 2) := by
    unfold f670928; rw [hq, hN, map_div₀, map_pow]
  obtain ⟨s, hR, hz, -⟩ := w512847
  have w910240 : f670928 D w (v992182 s a) = f670928 D w a ∧ o097893 w (v992182 s a) = o097893 w a ∧
      o153732 D w (v992182 s a) = o153732 D w a ∧ e721402 w (v992182 s a) = w (a 0 / a 2) := by
    cases s
    · exact ⟨rfl, rfl, rfl, hem⟩
    · refine ⟨w304026 _ _, w547799 _ heq, w858483 _ _, ?_⟩
      have hR' : w022940 D w δ (w023256 a) := hR
      unfold w022940 at hR'
      rw [if_neg (by rw [w868604]; exact lt_irrefl _), w055391] at hR'
      show e721402 w (w023256 a) = _
      rw [w868604, ← hem, hR'.1]
  obtain ⟨hs1, w344415, w874173, w122819⟩ := w910240
  unfold w211410 at hz
  have hpos : p531163 D w (v992182 s a) ≤ X ^ 2 := hz ▸ le_max_of_le_left (le_max_right _ _)
  have w285993 : (o153732 D w a * f670928 D w a) ^ 2 ≤ X ^ 2 := by
    rw [← hs1, ← w874173]; exact hz ▸ le_max_of_le_left (le_max_left _ _)
  have h4 : w 4 < 1 := (w921084 hw).1.trans_lt hw
  obtain ⟨m, hm0, hmw, w930122⟩ : ∃ m : F, m ≠ 0 ∧
      w m = max (w (v641011 a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) ∧ w m < w (a 0 / a 2) ^ 8 := by
    rcases le_total (w (v641011 a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) with h | h
    · refine ⟨4 * (a 0 / a 2) ^ 8, ?_, ?_, ?_⟩
      · exact mul_ne_zero (by norm_num) (pow_ne_zero _ (div_ne_zero (w713276 0) (w713276 2)))
      · rw [max_eq_right h, map_mul, map_pow]
      · rw [map_mul, map_pow]
        exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr hc0) 8) h4
    · exact ⟨v641011 a / a 2 ^ 8, div_ne_zero hbe (pow_ne_zero _ (w713276 2)), (max_eq_left h).symm, hlt⟩
  have w056908 : p531163 D w (v992182 s a) = w ((v132842 D a q.1 q.2 / a 2 ^ 2) ^ 4 * (v641011 a / a 2 ^ 8) ^ 2 /
      ((a 0 / a 2) ^ 4 * m)) := by
    unfold p531163; rw [hs1, w344415, w122819, hep, hnb, ← hmw]; simp only [map_mul, map_div₀, map_pow]
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have hg : v641011 a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (w713276 3))
  have w238992 := w566860 hap hw hg hh
  have w400209 := w978337 hap hh
  rw [w322228 δ heq w713276 hbe]
  set E2 := δ (v641011 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) / (v641011 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) -
    δ (v641011 a / a 3 ^ 8) / (v641011 a / a 3 ^ 8) + 8 * (δ (a 1 / a 3) / (a 1 / a 3)) with w430294
  set w926895 := δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3) with w832463
  have f1 : w (v132842 D a 3 1 / v132842 D a q.1 q.2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hqw)).mpr (hmax 3 1)
  have w207706 : w (a 2 / a 3) = 1 := by rw [map_div₀, h23, div_self (hwa 3)]
  have w816711 : w (a 0 / a 1) = 1 := by rw [map_div₀, w254759, div_self (hwa 1)]
  have w182488 : w (a 0 / a 2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr (hwa 2))).mpr hle
  have hne' := w713276
  have h0 := w713276 0; have h1 := w713276 1; have h2 := w713276 2; have h3 := w713276 3
  refine Valuation.map_add_lt _ ?_ ?_
  ·
    have key : (v641011 a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 =
        (v132842 D a q.1 q.2 / a 2 ^ 2) ^ 4 * (v641011 a / a 2 ^ 8) ^ 2 / ((a 0 / a 2) ^ 4 * m) *
        ((v132842 D a 3 1 / v132842 D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 * (a 0 / a 1) ^ 12 *
          (m / (a 0 / a 2) ^ 8)) := by
      unfold lam
      field_simp
    have f2 : w (E2 / 2) ≤ 1 := by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr w503105)).mpr w238992
    have w337210 : w (m / (a 0 / a 2) ^ 8) < 1 := by
      rw [map_div₀, map_pow]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.mpr hc0) 8)).mpr w930122
    have hr : w ((v132842 D a 3 1 / v132842 D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 *
        (a 0 / a 1) ^ 12 * (m / (a 0 / a 2) ^ 8)) < 1 := by
      simp only [map_mul, map_pow, w207706, w816711, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one₀ (pow_le_one₀ zero_le f1) zero_le
        (pow_le_one₀ zero_le f2))) w337210
    have hP : 0 < w ((v132842 D a q.1 q.2 / a 2 ^ 2) ^ 4 * (v641011 a / a 2 ^ 8) ^ 2 /
        ((a 0 / a 2) ^ 4 * m)) := by
      refine zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ?_)
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero w190203 (pow_ne_zero _ h2)))
        (pow_ne_zero _ (div_ne_zero hbe (pow_ne_zero _ h2))))
        (mul_ne_zero (pow_ne_zero _ (div_ne_zero h0 h2)) hm0)
    have hsq : w (v641011 a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 < X ^ 2 := by
      rw [← map_pow, key, map_mul]
      exact (mul_lt_of_lt_one_right hP hr).trans_le (w056908 ▸ hpos)
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  ·
    have key : -4 * w926895 * a 0 ^ 7 * v132842 D a 0 1 * v132842 D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) =
        v132842 D a 0 1 / a 2 ^ 2 * (v132842 D a q.1 q.2 / a 2 ^ 2) *
        ((v132842 D a 3 1 / v132842 D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
          (-4 * w926895)) := by
      field_simp
    have g1 : w (-4 * w926895) < 1 := by
      rw [map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (h4.le)).trans_lt (w400209.trans_lt hw)
    have hr : w ((v132842 D a 3 1 / v132842 D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
        (-4 * w926895)) < 1 := by
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, w207706, w816711, one_pow, one_pow, mul_one,
        mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one₀ f1 zero_le w182488)) g1
    have hp0 : 0 < w (v132842 D a 0 1 / a 2 ^ 2) * w (v132842 D a q.1 q.2 / a 2 ^ 2) := by
      refine zero_lt_iff.mpr (mul_ne_zero ?_ ?_) <;> rw [map_div₀, map_pow] <;>
        exact div_ne_zero (by assumption) (pow_ne_zero _ (hwa 2))
    have hnn : w (v132842 D a 0 1 / a 2 ^ 2) ≤ o153732 D w a := by
      unfold o153732
      rw [hN, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have w729954 : o153732 D w a * f670928 D w a ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp w285993
    rw [key, map_mul, map_mul]
    calc w (v132842 D a 0 1 / a 2 ^ 2) * w (v132842 D a q.1 q.2 / a 2 ^ 2) * _
        < w (v132842 D a 0 1 / a 2 ^ 2) * w (v132842 D a q.1 q.2 / a 2 ^ 2) :=
          mul_lt_of_lt_one_right hp0 hr
      _ ≤ o153732 D w a * f670928 D w a := by rw [hep]; exact mul_le_mul' hnn le_rfl
      _ ≤ X := w729954

theorem w784413 [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : v090508 2 w δ) (w050337 : w897359 D a) (w512847 : v238800 D w δ a X)
    (hb : o097893 w a ≠ v081207 w a ^ 8) : w (w163276 D δ (w023256 a) - w163276 D δ a) < X := by
  have w254759 := w508980 (w := w) w050337.eq hb
  have w876376 : (w023256 a) 0 ^ 8 + (w023256 a) 3 ^ 8 = (w023256 a) 1 ^ 8 + (w023256 a) 2 ^ 8 := by
    show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -w050337.eq
  have h23 : w (a 2) = w (a 3) :=
    w508980 (w := w) (a := w023256 a) w876376 (by rw [w547799 w w050337.eq, w804129]; exact hb)
  have hbe : v641011 a ≠ 0 := sub_ne_zero.mpr w050337.off.1
  rcases le_total (w (a 0)) (w (a 2)) with hle | hle
  · exact w265657 hw hap w050337.eq w050337.ne hbe (w050337.w727026 0 1 (by decide)) w512847 w254759 h23 hle hb
  · have := w265657 (a := w023256 a) hw hap w876376 (fun i => by fin_cases i <;> exact w050337.ne _)
      (by rw [w030966 w050337.eq]; exact hbe) (w050337.w727026 2 3 (by decide)) (w696016 w512847) h23 w254759
      hle (by rw [w547799 w w050337.eq, w804129]; exact hb)
    rwa [w055391, Valuation.map_sub_swap] at this

theorem w784084 [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : v090508 2 w δ) (w050337 : w897359 D a)
    (h : v359527 D w δ a X) : v359527 D w δ (w023256 a) X := by
  obtain ⟨w512847, w574403⟩ := h
  refine ⟨w696016 w512847, ?_⟩
  rw [w547799 w w050337.eq, w804129]
  by_cases hb : o097893 w a = v081207 w a ^ 8
  · exact Or.inl hb
  right
  rcases w574403 with h | h
  · exact absurd h hb
  rw [← h]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [h]
  exact w784413 hw hap w050337 w512847 hb

end w639873

theorem w639873 : v905648 := by
  intro K F _ _ _ _ _ D S a z X _ w050337 L hF hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  obtain ⟨hX, w088828, h0, hd⟩ := hF
  exact ⟨⟨hX, w088828, w639873.w784084 h2 S.w121116 w050337 h0,
    fun d => w639873.w784084 (w639873.w732414 S h2 d) (S.ap d) w050337 (hd d)⟩,
    w639873.w291804 hS⟩

end w439130.w376741
