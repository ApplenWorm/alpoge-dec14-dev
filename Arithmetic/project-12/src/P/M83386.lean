import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w034741


theorem rep {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (w553964 γ, -w875373 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [w553964, w875373]

theorem w857264 (r : ℝ) (n : ℤ) :
    w553964 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [w553964]

theorem w318744 (r : ℝ) (n : ℤ) :
    w875373 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [w875373]

theorem w352937 (r s : ℝ) (m n : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ m < n := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem w309752 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x * y) = w553964 x + w553964 y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, w857264]

theorem w295601 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x * y) = w875373 x + w875373 y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, w318744]
  ring


section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w312799 (w : Valuation F Γ) (a : Fin 4 → F) :
    n746359 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem w146908 (w : Valuation F Γ) (a : Fin 4 → F) : n746359 w (w023256 a) = n746359 w a := by
  rw [w312799, w312799]; simp [w023256, max_comm]

theorem w651111 (w : Valuation F Γ) (a : Fin 4 → F) :
    e721402 w (w023256 a) = max (w (a 2)) (w (a 3)) / n746359 w a := by
  rw [e721402, w146908]; simp [w023256]

theorem w055391 (a : Fin 4 → F) : w023256 (w023256 a) = a := by
  funext i; fin_cases i <;> rfl

theorem w505736 (w : Valuation F Γ) : w 2 ≤ 1 := by
  have : (2 : F) = 1 + 1 := by norm_num
  rw [this]; exact (Valuation.map_add w 1 1).trans (by simp)

theorem w306299 (w : Valuation F Γ) : w 4 = w 2 ^ 2 := by
  rw [← map_pow]; norm_num

theorem w312159 (w : Valuation F Γ) : w 4 ≤ 1 := by
  rw [w306299]; exact pow_le_one₀ zero_le (w505736 w)

theorem w092623 (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) : n746359 w a ≠ 0 := by
  rw [w312799]; intro h0
  have : w (a 0) ≤ 0 := h0 ▸ le_max_of_le_left (le_max_left _ _)
  exact h 0 ((Valuation.zero_iff w).mp (le_antisymm this zero_le))

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w011714 (a : Fin 4 → F) : v992182 false a = a := rfl
theorem w681063 (a : Fin 4 → F) : v992182 true a = w023256 a := rfl

theorem w198439 (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) : n746359 w (v992182 s a) = n746359 w a := by
  cases s
  · rfl
  · exact w146908 w a

theorem w619546 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (s : Bool)
    (hR : w022940 D w δ (v992182 s a)) : e721402 w (v992182 s a) = v081207 w a := by
  have hN : 0 < n746359 w a := zero_lt_iff.mpr (w092623 w a ha)
  have hM : n746359 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := w312799 w a
  have hem : e721402 w a = max (w (a 0)) (w (a 1)) / n746359 w a := rfl
  have w128328 := w651111 w a
  have w890153 : v081207 w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / n746359 w a := rfl
  set p := max (w (a 0)) (w (a 1))
  set q := max (w (a 2)) (w (a 3))
  have w618899 : p ≤ n746359 w a := hM ▸ le_max_left _ _
  have w329053 : q ≤ n746359 w a := hM ▸ le_max_right _ _
  cases s
  · rw [w011714] at hR ⊢
    rw [hem, w890153]; congr 1
    unfold w022940 at hR
    split_ifs at hR with h
    · rw [hem, div_lt_one₀ hN] at h
      have : p < q := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      exact (min_eq_left this.le).symm
    · rw [hem, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [w128328, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm w618899 h, h1, min_self]
  · rw [w681063] at hR ⊢
    rw [w128328, w890153]; congr 1
    unfold w022940 at hR
    split_ifs at hR with h
    · rw [w128328, div_lt_one₀ hN] at h
      have : q < p := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact h
        · exact absurd h (lt_irrefl _)
      exact (min_eq_right this.le).symm
    · rw [w128328, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [w055391, hem, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm w329053 h, h1, min_self]

theorem w728867 (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    v641011 a = a 2 ^ 8 - a 3 ^ 8 := by
  rw [v641011]; linear_combination heq

theorem w269393 (w : Valuation F Γ) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (s : Bool) : o097893 w (v992182 s a) = o097893 w a := by
  cases s
  · rfl
  · rw [w681063, o097893, o097893, w146908, w728867 a heq]; rfl

theorem w503539 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : w623087 w a) :
    w (a 0) = w (a 1) ∧ w (a 2) = w (a 3) := by
  have hN : 0 < n746359 w a := zero_lt_iff.mpr (w092623 w a ha)
  have w393059 : 0 < n746359 w a ^ 8 := pow_pos hN 8
  set m := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3)))
  have hb : w (v641011 a) < m ^ 8 := by
    have h1 : o097893 w a < (m / n746359 w a) ^ 8 :=
      lt_of_lt_of_le hn (mul_le_of_le_one_left zero_le (w312159 w))
    rw [o097893, div_pow] at h1
    exact (div_lt_div_iff_of_pos_right w393059).mp h1
  have key : ∀ x y : F, v641011 a = x ^ 8 - y ^ 8 → m ≤ max (w x) (w y) → w x = w y := by
    intro x y hxy hm
    by_contra w713276
    have w683818 : m ^ 8 ≤ max (w x) (w y) ^ 8 := pow_le_pow_left₀ zero_le hm 8
    rcases lt_or_gt_of_ne w713276 with h | h
    · have w376869 : w (x ^ 8) < w (y ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_right _ w376869, map_pow] at hb
      rw [max_eq_right h.le] at w683818; exact absurd (lt_of_lt_of_le hb w683818) (lt_irrefl _)
    · have w376869 : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_left _ w376869, map_pow] at hb
      rw [max_eq_left h.le] at w683818; exact absurd (lt_of_lt_of_le hb w683818) (lt_irrefl _)
  exact ⟨key _ _ rfl (min_le_left _ _), key _ _ (w728867 a heq) (min_le_right _ _)⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w564527 (a : Fin 4 → F) (k : Fin 4) : w023256 a k = a (![2, 3, 0, 1] k) := by
  fin_cases k <;> rfl

theorem w861847 (w : Valuation F Γ) (a : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D (w023256 a) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2) := by
  apply Finset.sup_le
  rintro ⟨i, j⟩ -
  have : v132842 D (w023256 a) i j = v132842 D a (![2, 3, 0, 1] i) (![2, 3, 0, 1] j) := by
    simp only [v132842, w564527]
  rw [this]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (_, _))

theorem w017258 (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    f670928 D w (v992182 s a) = f670928 D w a := by
  cases s
  · rfl
  · rw [w681063, f670928, f670928, w146908]
    congr 1
    apply le_antisymm (w861847 w a)
    have := w861847 (D := D) w (w023256 a)
    rwa [w055391] at this

theorem w868183 (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    o153732 D w (v992182 s a) = o153732 D w a := by
  cases s
  · rfl
  · rw [w681063, o153732, o153732, w146908, max_comm]; rfl

theorem w931963 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    w (v132842 D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
  have hN : 0 < n746359 w a ^ 2 := pow_pos (zero_lt_iff.mpr (w092623 w a ha)) 2
  rw [f670928, div_mul_cancel₀ _ hN.ne']
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem w578622 (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x * y = a 1 * a 3) :
    w129178 D a ^ 2 =
      (v132842 D a 3 1 / y ^ 2) ^ 4 * (v641011 a / y ^ 8) ^ 2 / ((x / y) ^ 4 * (4 * (x / y) ^ 8)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : w129178 D a = v132842 D a 3 1 ^ 2 * v641011 a / (2 * (a 1 * a 3) ^ 6) := by
    simp only [w129178, lam]; field_simp
  rw [e, ← hxy]; field_simp; ring

theorem w640557 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (w050337 : w897359 D a)
    (hz : v238800 D w δ a X) (hn : w623087 w a) (h2 : (2 : F) ≠ 0) : w (w129178 D a) ≤ X := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have ha := w050337.ne
  have hN : 0 < n746359 w a := zero_lt_iff.mpr (w092623 w a ha)
  obtain ⟨w254759, h23⟩ := w503539 w a ha w050337.eq hn
  have hem := w619546 w δ a ha s hR
  have hpos : p531163 D w (v992182 s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [p531163, hem, w269393 w a w050337.eq, w017258] at hpos
  rw [max_eq_right hn.le] at hpos
  have hnA : n746359 w a = max (w (a 1)) (w (a 3)) := by rw [w312799, w254759, h23, max_self, max_self]
  have w890153 : v081207 w a = min (w (a 1)) (w (a 3)) / n746359 w a := by
    rw [v081207, w254759, h23, max_self, max_self]
  have hep : w (v132842 D a 3 1) / n746359 w a ^ 2 ≤ f670928 D w a := by
    rw [div_le_iff₀ (pow_pos hN 2)]; exact w931963 w a ha 3 1
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 1)
  have w466624 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 3)
  have w863007 : 0 < v081207 w a := by
    rw [w890153]; apply div_pos _ hN
    rcases min_choice (w (a 1)) (w (a 3)) with h | h <;> rw [h] <;> exact zero_lt_iff.mpr ‹_›
  have hden : 0 < v081207 w a ^ 4 * (w 4 * v081207 w a ^ 8) := by
    have : (0 : Γ) < w 4 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2))
    exact mul_pos (pow_pos w863007 4) (mul_pos this (pow_pos w863007 8))
  suffices h : w (w129178 D a) ^ 2 ≤ X ^ 2 from
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine le_trans ?_ hpos
  calc w (w129178 D a) ^ 2
      = (w (v132842 D a 3 1) / n746359 w a ^ 2) ^ 4 * o097893 w a ^ 2 / (v081207 w a ^ 4 * (w 4 * v081207 w a ^ 8)) := by
        rw [o097893, w890153, hnA]
        rcases le_total (w (a 1)) (w (a 3)) with h | h
        · rw [min_eq_left h, max_eq_right h, ← map_pow,
            w578622 a ha (a 1) (a 3) (ha 1) (ha 3) rfl]
          simp only [map_div₀, map_mul, map_pow]
        · rw [min_eq_right h, max_eq_left h, ← map_pow,
            w578622 a ha (a 3) (a 1) (ha 3) (ha 1) (mul_comm _ _)]
          simp only [map_div₀, map_mul, map_pow]
    _ ≤ f670928 D w a ^ 4 * o097893 w a ^ 2 / (v081207 w a ^ 4 * (w 4 * v081207 w a ^ 8)) := by
        rw [div_le_div_iff_of_pos_right hden]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hep 4) le_rfl
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

def w563421 (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 0 ^ 7 * v132842 D a 1 0 / a 1) / (2 * a 1 ^ 4 * a 3 ^ 4)
def w144969 (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 2 ^ 7 * v132842 D a 3 2 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)

theorem w265577 (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (w376869 : (8 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  apply mul_left_cancel₀ w376869
  norm_num at h
  linear_combination h

theorem w724829 (a : Fin 4 → F) (w050337 : w897359 D a) (w376869 : (8 : F) ≠ 0) : w129178 D a = w144969 D a - w563421 D a := by
  have h1 := w050337.ne 1
  have h3 := w050337.ne 3
  have hd := w265577 (D := D) a w050337.eq w376869
  have w724196 : a 1 * a 2 ^ 7 * v132842 D a 3 2 - a 0 ^ 7 * a 3 * v132842 D a 1 0 = v132842 D a 3 1 * v641011 a := by
    simp only [v132842, v641011]
    linear_combination (-(a 1 * a 3)) * hd + (a 1 * D (a 3)) * w050337.eq
  have w036682 : a 2 ^ 7 * v132842 D a 3 2 / a 3 - a 0 ^ 7 * v132842 D a 1 0 / a 1 = lam D a * v641011 a := by
    rw [lam]; field_simp
    linear_combination w724196
  simp only [w129178, w563421, w144969]
  rw [← sub_div, ← mul_sub, w036682]; ring
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w401354 (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) : 0 < w 2 :=
  zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)

theorem v094816 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : o153732 D w a * f670928 D w a ≤ w 2 * X) (i j : Fin 4) (g : F)
    (hg : w g ≤ max (w (v132842 D a 0 1)) (w (v132842 D a 2 3))) :
    w (v132842 D a i j) * w g / (w 2 * n746359 w a ^ 4) ≤ X := by
  have hN : 0 < n746359 w a := zero_lt_iff.mpr (w092623 w a ha)
  have hN2 : 0 < n746359 w a ^ 2 := pow_pos hN 2
  rw [div_le_iff₀ (mul_pos (w401354 w h2) (pow_pos hN 4))]
  have hg' : w g ≤ o153732 D w a * n746359 w a ^ 2 := by
    rw [o153732, div_mul_cancel₀ _ hN2.ne']; exact hg
  calc w (v132842 D a i j) * w g ≤ (f670928 D w a * n746359 w a ^ 2) * (o153732 D w a * n746359 w a ^ 2) :=
        mul_le_mul' (w931963 w a ha i j) hg'
    _ = (o153732 D w a * f670928 D w a) * n746359 w a ^ 4 := by
        rw [show n746359 w a ^ 4 = n746359 w a ^ 2 * n746359 w a ^ 2 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]
    _ ≤ (w 2 * X) * n746359 w a ^ 4 := mul_le_mul' hnn le_rfl
    _ = X * (w 2 * n746359 w a ^ 4) := by simp only [mul_comm, mul_left_comm]

theorem w649164 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : o153732 D w a * f670928 D w a ≤ w 2 * X) (w254759 : w (a 0) = w (a 1)) (hnA : n746359 w a = w (a 3)) :
    w (w563421 D a) ≤ X * (w (a 1) / w (a 3)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : w563421 D a = v132842 D a 3 1 * v132842 D a 1 0 / (2 * a 3 ^ 4) * (a 1 / a 3) * (a 0 / a 1) ^ 7 := by
    simp only [w563421, lam]; field_simp
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr h1
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 0), w254759, div_self hw1, one_pow, mul_one,
    map_div₀ w (a 1) (a 3)]
  apply mul_le_mul' _ le_rfl
  have := v094816 w a ha X h2 hnn 3 1 (v132842 D a 1 0) (by
    rw [show v132842 D a 1 0 = -v132842 D a 0 1 by simp only [v132842]; ring, Valuation.map_neg]
    exact le_max_left _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem w025587 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : o153732 D w a * f670928 D w a ≤ w 2 * X) (h23 : w (a 2) = w (a 3)) (hnA : n746359 w a = w (a 1)) :
    w (w144969 D a) ≤ X * (w (a 3) / w (a 1)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : w144969 D a = v132842 D a 3 1 * v132842 D a 3 2 / (2 * a 1 ^ 4) * (a 3 / a 1) * (a 2 / a 3) ^ 7 := by
    simp only [w144969, lam]; field_simp
  have w466624 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 2), h23, div_self w466624, one_pow, mul_one,
    map_div₀ w (a 3) (a 1)]
  apply mul_le_mul' _ le_rfl
  have := v094816 w a ha X h2 hnn 3 1 (v132842 D a 3 2) (by
    rw [show v132842 D a 3 2 = -v132842 D a 2 3 by simp only [v132842]; ring, Valuation.map_neg]
    exact le_max_right _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem w623269 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (w050337 : w897359 D a) (h2 : (2 : F) ≠ 0) (w376869 : (8 : F) ≠ 0) (hz : v238800 D w δ a X) (hn : w623087 w a)
    (hnn : o153732 D w a * f670928 D w a ≤ w 2 * X) :
    w (w563421 D a) ≤ X ∧ w (w144969 D a) ≤ X ∧ (w (a 1) < w (a 3) → w (w563421 D a) < X) ∧
      (w (a 3) < w (a 1) → w (w144969 D a) < X) := by
  have ha := w050337.ne
  obtain ⟨w254759, h23⟩ := w503539 w a ha w050337.eq hn
  have hE := w640557 w δ a X w050337 hz hn h2
  have he := w724829 a w050337 w376869
  have w966046 : 0 < X := zero_lt_iff.mpr hX
  have hw1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  have w466624 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  have hnA : n746359 w a = max (w (a 1)) (w (a 3)) := by rw [w312799, w254759, h23, max_self, max_self]
  rcases le_total (w (a 1)) (w (a 3)) with h | h
  · have hA := w649164 w a ha X h2 hnn w254759 (by rw [hnA, max_eq_right h])
    have hA' : w (w563421 D a) ≤ X :=
      hA.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ w466624).mpr h))
    have hB : w (w144969 D a) ≤ X := by
      rw [show w144969 D a = w129178 D a + w563421 D a by rw [he]; ring]
      exact (Valuation.map_add w _ _).trans (max_le hE hA')
    refine ⟨hA', hB, fun hl => ?_, fun hl => absurd h (not_le.mpr hl)⟩
    exact lt_of_le_of_lt hA (mul_lt_of_lt_one_right w966046 ((div_lt_one₀ w466624).mpr hl))
  · have hB := w025587 w a ha X h2 hnn h23 (by rw [hnA, max_eq_left h])
    have hB' : w (w144969 D a) ≤ X :=
      hB.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ hw1).mpr h))
    have hA : w (w563421 D a) ≤ X := by
      rw [show w563421 D a = w144969 D a - w129178 D a by rw [he]; ring]
      exact (Valuation.map_sub w _ _).trans (max_le hB' hE)
    refine ⟨hA, hB', fun hl => absurd h (not_le.mpr hl), fun hl => ?_⟩
    exact lt_of_le_of_lt hB (mul_lt_of_lt_one_right w966046 ((div_lt_one₀ hw1).mpr hl))

theorem w577878 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (w050337 : w897359 D a)
    (hz : v238800 D w δ a X) (hX : X ≤ w 2 * (v081207 w a * f670928 D w a) ^ 2) :
    o153732 D w a * f670928 D w a ≤ w 2 * X := by
  obtain ⟨s, hR, hz2, hN⟩ := hz
  have hem := w619546 w δ a w050337.ne s hR
  rw [w359541, if_pos, w868183, w017258] at hN
  · exact hN
  · rw [hz2, hem, w017258]; exact pow_le_pow_left₀ zero_le hX 2
end

theorem w814998 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w553964 (x ^ n) = n * w553964 x := by
  induction n with
  | zero => simp [w553964]; rfl
  | succ n ih => rw [pow_succ, w309752 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem w650837 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w875373 (x ^ n) = n * w875373 x := by
  induction n with
  | zero => simp [w875373]; rfl
  | succ n ih => rw [pow_succ, w295601 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem w665801 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x / y) = w553964 x - w553964 y := by
  have := w309752 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at this; linarith

theorem w094607 : w553964 (1 : Γ) = 0 := by simp [w553964]; rfl

theorem w982526 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : w553964 x < w553964 y) : x < y := by
  rw [rep hx, rep hy, w352937]; exact Or.inl h

theorem w425041 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) (w088828 : w875373 x = w875373 y) :
    w553964 x < w553964 y := by
  rw [rep hx, rep hy, w352937, w088828] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

theorem w553164 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) (hl : w553964 x = w553964 y)
    (w088828 : w875373 y = 0) : 0 ≤ w875373 x := by
  by_contra hc
  apply absurd h (not_le.mpr _)
  rw [rep hx, rep hy, w352937, hl, w088828]
  exact Or.inr ⟨rfl, by omega⟩

theorem w214285 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : w553964 x = w553964 y) (h2 : w875373 x = w875373 y) :
    x = y := by
  rw [rep hx, rep hy, h1, h2]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w958249 (S : v895175 2 K F D) (d : S.Dir) {g h : F} (hgh : S.w579066 g < S.w579066 h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    intro h0; rw [h0, map_zero] at hgh; exact absurd hgh (not_lt.mpr zero_le)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hh)
  have w629515 := (Valuation.ne_zero_iff S.w579066).mpr hg
  have w549488 := (Valuation.ne_zero_iff S.w579066).mpr hh
  have l := w425041 w629515 w549488 hgh (by rw [S.w342915, S.w342915])
  rw [← S.size d, ← S.size d] at l
  exact w982526 ((Valuation.ne_zero_iff _).mpr hg) ((Valuation.ne_zero_iff _).mpr hh) l

theorem w983798 (S : v895175 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (w088828 : w875373 X = 0)
    (h0 : S.w579066 g = X) (hd : ∀ d, S.w d g ≤ X) : ∀ d, S.w d g = X := by
  have hg : g ≠ 0 := by intro h; rw [h, map_zero] at h0; exact hX h0.symm
  have nd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  have hl : ∀ d, w553964 (S.w d g) = w553964 X := fun d => by rw [S.size d, h0]
  have hnn : ∀ d, 0 ≤ w875373 (S.w d g) := fun d => w553164 (nd d) hX (hd d) (hl d) w088828
  intro d
  have hle := single_le_finsum d (S.fin g) hnn
  rw [S.sum g] at hle
  exact w214285 (nd d) hX (hl d) (by rw [w088828]; exact le_antisymm hle (hnn d))

theorem w682856 (S : v895175 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (w088828 : w875373 X = 0)
    (h0 : S.w579066 g ≤ X) (hd : ∀ d, S.w d g ≤ X) (d1 : S.Dir) (h1 : S.w d1 g < X) : S.w579066 g < X := by
  by_contra hc
  have := w983798 S g X hX w088828 (le_antisymm h0 (not_lt.mp hc)) hd d1
  exact absurd h1 (by rw [this]; exact lt_irrefl _)
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w861554 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (hn : w623087 w a) :
    w (v641011 a) < w 4 * min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ^ 8 := by
  have w393059 : 0 < n746359 w a ^ 8 := pow_pos (zero_lt_iff.mpr (w092623 w a ha)) 8
  have h := hn
  rw [w623087, o097893, v081207, div_pow, ← mul_div_assoc] at h
  exact (div_lt_div_iff_of_pos_right w393059).mp h

theorem w726485 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : w623087 w a) :
    w (v641011 a) < w (4 * a 1 ^ 8) ∧ w (v641011 a) < w (4 * a 3 ^ 8) := by
  obtain ⟨w254759, h23⟩ := w503539 w a ha heq hn
  have h := w861554 w a ha hn
  rw [w254759, h23, max_self, max_self] at h
  rw [map_mul, map_pow, map_mul, map_pow]
  exact ⟨h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_left _ _) 8)),
    h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_right _ _) 8))⟩

theorem w814136 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (h1 : w (v641011 a) < w (4 * a 1 ^ 8)) (h3 : w (v641011 a) < w (4 * a 3 ^ 8)) : w623087 w a := by
  have w393059 : 0 < n746359 w a ^ 8 := pow_pos (zero_lt_iff.mpr (w092623 w a ha)) 8
  rw [w623087, o097893, v081207, div_pow, ← mul_div_assoc, div_lt_div_iff_of_pos_right w393059]
  rw [map_mul, map_pow] at h1 h3
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;> rw [h]
  · exact h1.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))
  · exact h3.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))

theorem w081419 (S : v895175 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : w623087 S.w579066 a) : w623087 (S.w d) a := by
  obtain ⟨h1, h3⟩ := w726485 S.w579066 a ha heq hn
  exact w814136 (S.w d) a ha (w958249 S d h1) (w958249 S d h3)

theorem w434959 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (w050337 : w897359 D a)
    (hz : v238800 D w δ a X) (w890153 : v081207 w a = 1) (hX : X < w 2 * f670928 D w a ^ 2) : w623087 w a := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have hem := w619546 w δ a w050337.ne s hR
  have hpos : p531163 D w (v992182 s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [p531163, hem, w890153, w269393 w a w050337.eq, w017258, one_pow, one_pow, mul_one, one_mul] at hpos
  by_contra hn
  rw [w623087, w890153, one_pow, mul_one, not_lt] at hn
  rw [max_eq_left hn] at hpos
  have hnb : o097893 w a ≠ 0 := by
    rw [o097893]; apply div_ne_zero
    · rw [Valuation.ne_zero_iff, v641011]; exact sub_ne_zero.mpr w050337.off.1
    · exact pow_ne_zero _ (w092623 w a w050337.ne)
  rw [pow_two (o097893 w a), ← mul_assoc, mul_div_cancel_right₀ _ hnb] at hpos
  have h1 : (w 2 * f670928 D w a ^ 2) ^ 2 ≤ X ^ 2 := by
    rw [mul_pow, ← w306299, ← pow_mul, mul_comm]
    exact (mul_le_mul' le_rfl hn).trans hpos
  exact absurd h1 (not_le.mpr (pow_lt_pow_left₀ hX zero_le two_ne_zero))

theorem w492192 (S : v895175 2 K F D) (a : Fin 4 → F) : w875373 (f670928 D S.w579066 a) = 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w579066 (a i))
  rw [f670928, hq, n746359, hi, ← map_pow, ← map_div₀]
  exact S.w342915 _

theorem w418769 (S : v895175 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : w623087 S.w579066 a) (w890153 : v081207 S.w579066 a = 1) :
    w553964 (v081207 (S.w d) a) = 0 ∧ v081207 (S.w d) a ≠ 0 := by
  obtain ⟨w254759, h23⟩ := w503539 S.w579066 a ha heq hn
  obtain ⟨w704676, w417024⟩ := w503539 (S.w d) a ha heq (w081419 S d a ha heq hn)
  have hN := w092623 S.w579066 a ha
  have h13 : S.w579066 (a 1) = S.w579066 (a 3) := by
    rw [v081207, div_eq_one_iff_eq hN, w312799, w254759, h23, max_self, max_self] at w890153
    exact le_antisymm ((le_max_left _ _).trans (w890153 ▸ min_le_right _ _))
      ((le_max_right _ _).trans (w890153 ▸ min_le_left _ _))
  have n1 : S.w d (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have w074350 : S.w d (a 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 3)
  have w888256 : w553964 (S.w d (a 1)) = w553964 (S.w d (a 3)) := by rw [S.size, S.size, h13]
  have w553095 : v081207 (S.w d) a = min (S.w d (a 1)) (S.w d (a 3)) / max (S.w d (a 1)) (S.w d (a 3)) := by
    rw [v081207, w312799, w704676, w417024, max_self, max_self]
  have w159613 : w553964 (min (S.w d (a 1)) (S.w d (a 3))) = w553964 (S.w d (a 1)) := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact w888256.symm
  have hmax : w553964 (max (S.w d (a 1)) (S.w d (a 3))) = w553964 (S.w d (a 1)) := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact w888256.symm
  have w544947 : min (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  have w382937 : max (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  rw [w553095]
  exact ⟨by rw [w665801 w544947 w382937, w159613, hmax, sub_self], div_ne_zero w544947 w382937⟩

theorem w147729 (S : v895175 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (X L : Γ) (w966046 : X ≠ 0) (w088828 : w875373 X = 0)
    (hn : w623087 S.w579066 a) (w890153 : v081207 S.w579066 a = 1) (w262360 : v688224 D S.w579066 a = L)
    (w546845 : v688224 D (S.w d) a = L) (w430777 : X < S.w579066 2 * L ^ 2) (h2 : (2 : F) ≠ 0) :
    X ≤ S.w d 2 * (v081207 (S.w d) a * f670928 D (S.w d) a) ^ 2 := by
  obtain ⟨hl, hs0⟩ := w418769 S d a ha heq hn w890153
  have hep : f670928 D (S.w d) a = L * v081207 (S.w d) a := by
    rw [← w546845, v688224, div_mul_cancel₀ _ hs0]
  have hL : L ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero, mul_zero] at w430777; exact absurd w430777 (not_lt.mpr zero_le)
  have w798216 : w875373 L = 0 := by rw [← w262360, v688224, w890153, div_one, w492192]
  have w176819 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have w010462 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero _ hL
  apply le_of_lt
  rw [hep]
  have hA : v081207 (S.w d) a * (L * v081207 (S.w d) a) ≠ 0 := mul_ne_zero hs0 (mul_ne_zero hL hs0)
  apply w982526 w966046 (mul_ne_zero w176819 (pow_ne_zero _ hA))
  have h1 := w425041 w966046 (mul_ne_zero w010462 hL2) w430777
    (by rw [w088828, w295601 w010462 hL2, w650837 hL, w798216, S.w342915]; simp)
  rw [w309752 w010462 hL2, w814998 hL] at h1
  rw [w309752 w176819 (pow_ne_zero _ hA), w814998 hA, w309752 hs0 (mul_ne_zero hL hs0), w309752 hL hs0, hl,
    S.size]
  linarith

theorem w397800 (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (he : w e ≤ 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x * y - c * e) < 1 := by
  have : x * y - c * e = x * (y - e) + e * (x - c) := by ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hx, one_mul]; exact h2
  · rw [map_mul]
    calc w e * w (x - c) ≤ 1 * w (x - c) := mul_le_mul' he le_rfl
      _ < 1 := by rw [one_mul]; exact h1

theorem w992395 (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (hy : w y = 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x / y - c / e) < 1 := by
  have he : w e = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := y) (y := e)
      (by rw [Valuation.map_sub_swap, hy]; exact h2), hy]
  have hc : w c = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := x) (y := c)
      (by rw [Valuation.map_sub_swap, hx]; exact h1), hx]
  have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have he0 : e ≠ 0 := by intro h; rw [h, map_zero] at he; exact zero_ne_one he
  have : x / y - c / e = (e * (x - c) - c * (y - e)) / (y * e) := by field_simp; ring
  rw [this, map_div₀, map_mul, hy, he, mul_one, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
    (max_lt (by rw [map_mul, he, one_mul]; exact h1) (by rw [map_mul, hc, one_mul]; exact h2))

theorem w427538 (S : v895175 2 K F D) (a : Fin 4 → F) (w050337 : w897359 D a) (hn : w623087 S.w579066 a)
    (w890153 : v081207 S.w579066 a = 1) (w248070 : w492574 S a) :
    (∃ d, S.w d (a 1) < S.w d (a 3)) ∧ ∃ d, S.w d (a 3) < S.w d (a 1) := by
  have ha := w050337.ne
  have heq := w050337.eq
  obtain ⟨w254759, h23⟩ := w503539 S.w579066 a ha heq hn
  have hN := w092623 S.w579066 a ha
  have h13 : S.w579066 (a 1) = S.w579066 (a 3) := by
    rw [v081207, div_eq_one_iff_eq hN, w312799, w254759, h23, max_self, max_self] at w890153
    exact le_antisymm ((le_max_left _ _).trans (w890153 ▸ min_le_right _ _))
      ((le_max_right _ _).trans (w890153 ▸ min_le_left _ _))
  have w264725 : ∀ k, S.w579066 (a k) = S.w579066 (a 1) := by
    intro k; fin_cases k
    · exact w254759
    · rfl
    · exact h23.trans h13.symm
    · exact h13.symm
  have n1 : S.w579066 (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have one : ∀ i j, S.w579066 (a i / a j) = 1 := by
    intro i j; rw [map_div₀, w264725 i, w264725 j, div_self n1]
  have pos : ∀ (d : S.Dir) k, 0 < S.w d (a k) :=
    fun d k => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (ha k))
  have reg : ∀ i j, (∀ d, S.w d (a i) = S.w d (a j)) →
      ∃ c : K, S.w579066 (a i / a j - algebraMap K F c) < 1 := by
    intro i j h
    exact S.regular _ fun d => by rw [map_div₀, h d, div_self (pos d j).ne']
  obtain ⟨c0, w575353⟩ := reg 0 1 fun d => (w503539 _ a ha heq (w081419 S d a ha heq hn)).1
  obtain ⟨c2, r2⟩ := reg 2 3 fun d => (w503539 _ a ha heq (w081419 S d a ha heq hn)).2
  have key : (∃ c : K, S.w579066 (a 3 / a 1 - algebraMap K F c) < 1) → False := by
    rintro ⟨w915672, w080042⟩
    have w850106 : S.w579066 (algebraMap K F w915672) ≤ 1 := by
      rw [Valuation.map_eq_of_sub_lt S.w579066 (x := a 3 / a 1) (y := algebraMap K F w915672)
        (by rw [Valuation.map_sub_swap, one]; exact w080042), one]
    have happ : ∀ k, ∃ c : K, S.w579066 (a k / a 1 - algebraMap K F c) < 1 := by
      intro k; fin_cases k
      · exact ⟨c0, w575353⟩
      · refine ⟨1, ?_⟩
        simp only [Fin.mk_one, Fin.isValue, map_one]
        rw [div_self (ha 1), sub_self, map_zero]; exact zero_lt_one
      · refine ⟨c2 * w915672, ?_⟩
        have : a 2 / a 1 = a 2 / a 3 * (a 3 / a 1) := by field_simp [ha 1, ha 3]
        simp only [Fin.reduceFinMk, Fin.isValue]
        rw [this, map_mul]
        exact w397800 S.w579066 (one 2 3) w850106 r2 w080042
      · exact ⟨w915672, w080042⟩
    obtain ⟨i, j, -, hj⟩ := w248070
    obtain ⟨ci, hci⟩ := happ i
    obtain ⟨w391106, hcj⟩ := happ j
    apply hj (w391106 / ci)
    have : a j / a i = a j / a 1 / (a i / a 1) := by field_simp [ha 1, ha i]
    rw [this, map_div₀]
    exact w992395 S.w579066 (one j 1) (one i 1) hcj hci
  constructor
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    apply key
    exact S.regular _ fun d => by rw [map_div₀]; exact (div_le_one₀ (pos d 1)).mpr (hno d)
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀]; exact (div_le_one₀ (pos d 3)).mpr (hno d)
    apply key
    refine ⟨1 / c, ?_⟩
    rw [show a 3 / a 1 = 1 / (a 1 / a 3) by field_simp [ha 1, ha 3], map_div₀, map_one]
    exact w992395 S.w579066 (map_one _) (one 1 3) (by rw [sub_self, map_zero]; exact zero_lt_one) hc
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w359279 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : w623087 w a) (h : w (a 1) < w (a 3)) :
    e721402 w a < 1 := by
  obtain ⟨w254759, h23⟩ := w503539 w a ha heq hn
  have h3 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  rw [e721402, w312799, w254759, h23, max_self, max_self, max_eq_right h.le, div_lt_one₀ h3]
  exact h

theorem w580154 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : w623087 w a) (h : w (a 3) < w (a 1)) :
    e721402 w (w023256 a) < 1 := by
  obtain ⟨w254759, h23⟩ := w503539 w a ha heq hn
  have h1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  rw [w651111, w312799, w254759, h23, max_self, max_self, max_eq_left h.le, div_lt_one₀ h1]
  exact h
end
end w034741

theorem w034741 : v930451 v061018 := by
  unfold v930451 v061018 v783589
  intro _ _ _ K F _ _ _ _ _ D S a z X _ w050337 L w947021 hst
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have w376869 : (8 : F) ≠ 0 := by norm_num
  obtain ⟨w966046, w088828, hF0, w995398⟩ := w947021
  obtain ⟨w262360, w546845, -⟩ := hst
  have ha := w050337.ne
  have heq := w050337.eq
  refine ⟨fun hn => ?_, fun w430777 w890153 => ?_⟩
  · have hnd := fun d => w034741.w081419 S d a ha heq hn
    have w055743 := w034741.w640557 S.w579066 S.δ0 a X w050337 hF0.1 hn h2
    by_cases hlt : S.w579066 (w129178 D a) < X
    · exact Or.inl hlt
    · exact Or.inr (w034741.w983798 S _ X w966046 w088828 (le_antisymm w055743 (not_lt.mp hlt))
        fun d => w034741.w640557 (S.w d) (S.δ d) a X w050337 (w995398 d).1 (hnd d) h2)
  · have w371983 : v688224 D S.w579066 a = f670928 D S.w579066 a := by rw [v688224, w890153, div_one]
    have hn : w623087 S.w579066 a := w034741.w434959                    S.w579066 S.δ0 a X w050337 hF0.1 w890153
      (by rw [← w371983, w262360]; exact w430777)
    refine ⟨hn, fun w248070 => ?_⟩
    obtain ⟨⟨d1, w110546⟩, ⟨d2, w469865⟩⟩ := w034741.w427538            S a w050337 hn w890153 w248070
    have hnd := fun d => w034741.w081419 S d a                          ha heq hn
    have w277002 := w034741.w623269 S.w579066 S.δ0 a X                  w966046 w050337 h2 w376869 hF0.1 hn
      (w034741.w577878 S.w579066 S.δ0 a X w050337 hF0.1
        (by rw [w890153, one_mul, ← w371983, w262360]; exact w430777.le))
    have w236842 := fun d => w034741.w623269 (S.w                       d) (S.δ d) a X w966046 w050337 h2 w376869 (w995398 d).1
      (hnd d) (w034741.w577878 (S.w d) (S.δ d) a                        X w050337 (w995398 d).1
        (w034741.w147729 S d a ha heq X L w966046                       w088828 hn w890153 w262360 (w546845 d) w430777 h2))
    have hA := w034741.w682856 S (w034741.w563421                       D a) X w966046 w088828 w277002.1 (fun d => (w236842 d).1) d1
      ((w236842 d1).2.2.1 w110546)
    have hB := w034741.w682856 S (w034741.w144969                       D a) X w966046 w088828 w277002.2.1 (fun d => (w236842 d).2.1) d2
      ((w236842 d2).2.2.2 w469865)
    refine ⟨?_, ⟨d1, w034741.w359279 _ a ha heq (hnd                    d1) w110546⟩,
      ⟨d2, w034741.w580154 _ a ha heq (hnd                              d2) w469865⟩⟩
    rw [w034741.w724829 a w050337 w376869]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt              hB hA)

end w439130.w376741
