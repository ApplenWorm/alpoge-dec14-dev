import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w219236

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w968866 {x : Γ} (hx : x ≠ 0) : x = mk (w553964 x) (-w875373 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, w553964, w875373, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem w857264 (r : ℝ) (n : ℤ) : w553964 (mk r n) = r := by
  simp [w553964, mk]

theorem w318744 (r : ℝ) (n : ℤ) : w875373 (mk r n) = -n := by
  simp [w875373, mk]

theorem v568652 {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem v104093 {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem w850245 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

theorem v367859 {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite) (hsum : ∑ᶠ d, f d = 0)
    (hpos : ∀ d, 0 ≤ f d) (d0 : ι) : f d0 = 0 := by
  classical
  set s : Finset ι := hfin.toFinset ∪ {d0} with hs
  have hsub : Function.support f ⊆ ↑s := by
    intro d hd
    exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr hd)
  rw [finsum_eq_sum_of_support_subset f hsub] at hsum
  have h1 := Finset.single_le_sum (fun i _ => hpos i) (show d0 ∈ s by simp [hs])
  have h2 := hpos d0
  have h3 := Finset.sum_nonneg (fun i (_ : i ∈ s) => hpos i)
  omega

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w899637 (S : v895175 2 K F D) {x y : F} (h : S.w579066 x < S.w579066 y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx
    simp only [map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have e1 := w968866 ((Valuation.ne_zero_iff S.w579066).mpr hx)
  have e2 := w968866 ((Valuation.ne_zero_iff S.w579066).mpr hy)
  rw [S.w342915] at e1 e2
  rw [e1, e2, v104093] at h
  have w694113 := w968866 ((Valuation.ne_zero_iff (S.w d)).mpr hx)
  have w033666 := w968866 ((Valuation.ne_zero_iff (S.w d)).mpr hy)
  rw [S.size] at w694113 w033666
  rw [w694113, w033666, v104093]
  rcases h with h | ⟨_, h⟩
  · exact Or.inl h
  · simp at h

theorem w383959 (S : v895175 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir)
    (h : S.w d g ≤ S.w579066 g) : 0 ≤ w875373 (S.w d g) := by
  have e1 := w968866 ((Valuation.ne_zero_iff S.w579066).mpr hg)
  rw [S.w342915] at e1
  have w694113 := w968866 ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at w694113
  rw [w694113, e1, v568652] at h
  rcases h with h | ⟨_, h⟩
  · exact absurd h (lt_irrefl _)
  · omega

theorem w083477 (S : v895175 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir) (h : w875373 (S.w d g) = 0) :
    S.w d g = S.w579066 g := by
  have e1 := w968866 ((Valuation.ne_zero_iff S.w579066).mpr hg)
  rw [S.w342915] at e1
  have w694113 := w968866 ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at w694113
  rw [w694113, h]
  exact e1.symm

def v881710 (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 0)) (w (a 1))

def w066881 (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 2)) (w (a 3))

def w504903 (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)

def w797567 (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := v132842 D a i j / (a i * a j)

theorem w312799 (w : Valuation F Γ) (a : Fin 4 → F) : n746359 w a = max (v881710 w a) (w066881 w a) := by
  unfold n746359 v881710 w066881
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rcases w850245 i with rfl | rfl | rfl | rfl <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem w100984 (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) :
    v688224 D w a = w504903 D w a / (v881710 w a * w066881 w a) := by
  have h1 : v881710 w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 0)) (le_max_left _ _))
  have h2 : w066881 w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 2)) (le_max_left _ _))
  have hN : max (v881710 w a) (w066881 w a) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr h1) (le_max_left _ _))
  have hn : min (v881710 w a) (w066881 w a) ≠ 0 := by
    rcases min_choice (v881710 w a) (w066881 w a) with e | e <;> rw [e] <;> assumption
  show w504903 D w a / n746359 w a ^ 2 / (min (v881710 w a) (w066881 w a) / n746359 w a) = _
  rw [w312799, ← max_mul_min (v881710 w a) (w066881 w a)]
  field_simp

theorem w316143 (w : Valuation F Γ) {a : Fin 4 → F} (hs : w897359 D a) : 0 < w504903 D w a :=
  lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.w727026 0 1 (by decide)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (0, 1)))

theorem w527584 (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (v132842 D a i j) ≤ w504903 D w a :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem w408769 (a : Fin 4 → F) (i : Fin 4) : v132842 D a i i = 0 := by
  simp only [v132842]; ring

theorem w426264 (a : Fin 4 → F) (i j : Fin 4) : v132842 D a j i = -v132842 D a i j := by
  simp only [v132842]; ring

theorem w349835 (a : Fin 4 → F) (i j k : Fin 4) :
    a k * v132842 D a i j = a i * v132842 D a k j - a j * v132842 D a k i := by
  simp only [v132842]; ring

theorem w283568 (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) (i j k l : Fin 4) :
    w797567 D a k l - w797567 D a i j = w797567 D a j l - w797567 D a i k := by
  unfold w797567 v132842
  have := h i; have := h j; have := h k; have := h l
  field_simp
  ring

theorem w236119 [CharZero F] {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D he
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at h
  have w376869 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ w376869
  linear_combination h

theorem w350296 {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 2 ^ 7 * b 1 * v132842 D b 2 3 - b 0 ^ 7 * b 3 * v132842 D b 0 1 = v641011 b * v132842 D b 1 3 := by
  unfold v641011 v132842
  linear_combination (-(b 1 * D (b 3))) * he + (b 1 * b 3) * hD

theorem w746773 {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 3 ^ 7 * b 0 * v132842 D b 2 3 - b 1 ^ 7 * b 2 * v132842 D b 0 1 = v641011 b * v132842 D b 0 2 := by
  unfold v641011 v132842
  linear_combination (-(b 0 * D (b 2))) * he + (b 0 * b 2) * hD

end w219236

namespace w219236

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w245721 {x m T N : Γ} (hN : 0 < N) : x / N ^ 2 < m / N * (T / N ^ 2) ↔ N * x < m * T := by
  rw [div_mul_div_comm, div_lt_div_iff₀ (pow_pos hN 2) (mul_pos hN (pow_pos hN 2))]
  rw [show x * (N * N ^ 2) = (N * x) * N ^ 2 by ac_rfl]
  exact mul_lt_mul_iff_of_pos_right (pow_pos hN 2)

theorem w549646 (w : Valuation F Γ) {x y : F} {N : Γ} (hmax : max (w x) (w y) = N)
    (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hmax ▸ le_max_left _ _
  have hy : w y ≤ N := hmax ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e
  · have w254376 : w x = N := e ▸ hmax
    refine ⟨w254376, ?_⟩
    by_contra w713276
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, w254376]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy w713276) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hlt, map_pow, w254376] at h
    exact lt_irrefl _ h
  · have w328037 : w y = N := e ▸ hmax
    refine ⟨?_, w328037⟩
    by_contra w713276
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, w328037]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx w713276) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hlt, map_pow, w328037] at h
    exact lt_irrefl _ h

theorem w146908 (w : Valuation F Γ) (a : Fin 4 → F) : n746359 w (w023256 a) = n746359 w a := by
  rw [w312799, w312799, max_comm]
  rfl

theorem w623313 (a : Fin 4 → F) : w023256 a = fun i => a (i + 2) := by
  funext i
  rcases w850245 i with rfl | rfl | rfl | rfl <;> rfl

theorem w644190 (w : Valuation F Γ) (a : Fin 4 → F) : w504903 D w (w023256 a) = w504903 D w a := by
  have e : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  unfold w504903
  rw [w623313]
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D (fun i => a (i + 2)) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
    have h2 : v132842 D (fun i => a (i + 2)) (q.1 + 2) (q.2 + 2) = v132842 D a q.1 q.2 := by
      simp only [v132842, e]
    rw [h2] at this
    exact this

theorem w755921 [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F}
    (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (w713276 : ∀ i, b i ≠ 0) (hT : 0 < w504903 D w b)
    (hR : w022940 D w δ b) :
    w066881 w b * w (v132842 D b 0 1) < v881710 w b * w504903 D w b ∧ v881710 w b * w (v132842 D b 2 3) < w066881 w b * w504903 D w b ∧
    w (v132842 D b 0 1) < w504903 D w b ∧ w (v132842 D b 2 3) < w504903 D w b := by
  have hx : ∀ i, 0 < w (b i) := fun i => (Valuation.pos_iff w).mpr (w713276 i)
  have hm1 : 0 < v881710 w b := lt_of_lt_of_le (hx 0) (le_max_left _ _)
  have hNe : n746359 w b = max (v881710 w b) (w066881 w b) := w312799 w b
  have hN : 0 < n746359 w b := by rw [hNe]; exact lt_of_lt_of_le hm1 (le_max_left _ _)
  have w293733 : v881710 w b ≤ n746359 w b := hNe ▸ le_max_left _ _
  have w318941 : w066881 w b ≤ n746359 w b := hNe ▸ le_max_right _ _
  unfold w022940 at hR
  split_ifs at hR with hem
  · have w128328 : v881710 w b < n746359 w b := by
      have h := hem
      unfold e721402 at h
      rw [div_lt_iff₀ hN, one_mul] at h
      exact h
    have h1 : n746359 w b * w (v132842 D b 0 1) < v881710 w b * w504903 D w b := by
      have h := hR.1
      unfold w153357 e721402 f670928 at h
      exact (w245721 hN).mp h
    have w304552 : w066881 w b = n746359 w b := by
      rcases lt_max_iff.mp (hNe ▸ w128328) with h | h
      · exact absurd h (lt_irrefl _)
      · rw [hNe, max_eq_right h.le]
    have w047994 : w (v132842 D b 0 1) < w504903 D w b :=
      (mul_lt_mul_iff_of_pos_left hN).mp (h1.trans_le (mul_le_mul' w293733 le_rfl))
    have hbe : w (v641011 b) ≤ v881710 w b ^ 8 := by
      unfold v641011
      refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (le_max_left _ _) 8
      · exact pow_le_pow_left' (le_max_right _ _) 8
    have w683818 : v881710 w b ^ 8 < n746359 w b ^ 8 := pow_lt_pow_left₀ w128328 zero_le (by norm_num)
    have w039105 := w549646 w (x := b 2) (y := b 3) (N := n746359 w b) w304552 (by
      rw [show b 2 ^ 8 - b 3 ^ 8 = v641011 b by unfold v641011; linear_combination -he]
      exact hbe.trans_lt w683818)
    have hD := w236119 (D := D) he
    have hB : n746359 w b ^ 7 * (v881710 w b * w (v132842 D b 2 3)) ≤ v881710 w b ^ 8 * w504903 D w b := by
      have w387345 : v881710 w b ^ 7 * (n746359 w b * w (v132842 D b 0 1)) < v881710 w b ^ 8 * w504903 D w b := by
        rw [show v881710 w b ^ 8 * w504903 D w b = v881710 w b ^ 7 * (v881710 w b * w504903 D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_left h1 (pow_pos hm1 7)
      by_cases hk : w (b 0) ≤ w (b 1)
      · have hx1 : w (b 1) = v881710 w b := (max_eq_right hk).symm
        have e := w350296 he hD
        have w573381 := w.map_add (b 0 ^ 7 * b 3 * v132842 D b 0 1) (v641011 b * v132842 D b 1 3)
        rw [← eq_add_of_sub_eq' e] at w573381
        simp only [map_mul, map_pow, w039105.1, w039105.2, hx1] at w573381
        rw [show n746359 w b ^ 7 * (v881710 w b * w (v132842 D b 2 3)) =
          n746359 w b ^ 7 * v881710 w b * w (v132842 D b 2 3) from (mul_assoc _ _ _).symm]
        refine w573381.trans (max_le ?_ ?_)
        · refine le_trans ?_ w387345.le
          rw [show v881710 w b ^ 7 * (n746359 w b * w (v132842 D b 0 1)) =
            v881710 w b ^ 7 * n746359 w b * w (v132842 D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (w527584 w b 1 3)
      · have hx0 : w (b 0) = v881710 w b := (max_eq_left (le_of_not_ge hk)).symm
        have e := w746773 he hD
        have w573381 := w.map_add (b 1 ^ 7 * b 2 * v132842 D b 0 1) (v641011 b * v132842 D b 0 2)
        rw [← eq_add_of_sub_eq' e] at w573381
        simp only [map_mul, map_pow, w039105.1, w039105.2, hx0] at w573381
        rw [show n746359 w b ^ 7 * (v881710 w b * w (v132842 D b 2 3)) =
          n746359 w b ^ 7 * v881710 w b * w (v132842 D b 2 3) from (mul_assoc _ _ _).symm]
        refine w573381.trans (max_le ?_ ?_)
        · refine le_trans ?_ w387345.le
          rw [show v881710 w b ^ 7 * (n746359 w b * w (v132842 D b 0 1)) =
            v881710 w b ^ 7 * n746359 w b * w (v132842 D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (w527584 w b 0 2)
    have w743545 : 0 < n746359 w b ^ 7 := pow_pos hN 7
    have w321957 : v881710 w b ^ 7 < n746359 w b ^ 7 := pow_lt_pow_left₀ w128328 zero_le (by norm_num)
    have w260135 : w (v132842 D b 2 3) < w504903 D w b := by
      have h2 : n746359 w b ^ 7 * (v881710 w b * w (v132842 D b 2 3)) < n746359 w b ^ 7 * (v881710 w b * w504903 D w b) := by
        refine hB.trans_lt ?_
        rw [show v881710 w b ^ 8 * w504903 D w b = v881710 w b ^ 7 * (v881710 w b * w504903 D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_right w321957 (mul_pos hm1 hT)
      exact (mul_lt_mul_iff_of_pos_left hm1).mp ((mul_lt_mul_iff_of_pos_left w743545).mp h2)
    have A2 : v881710 w b * w (v132842 D b 2 3) < w066881 w b * w504903 D w b := by
      rw [w304552]
      have h2 : n746359 w b ^ 7 * (v881710 w b * w (v132842 D b 2 3)) < n746359 w b ^ 7 * (n746359 w b * w504903 D w b) := by
        refine hB.trans_lt ?_
        rw [show n746359 w b ^ 7 * (n746359 w b * w504903 D w b) = n746359 w b ^ 8 * w504903 D w b by
          rw [pow_succ (n746359 w b) 7, mul_assoc]]
        exact mul_lt_mul_of_pos_right w683818 hT
      exact (mul_lt_mul_iff_of_pos_left w743545).mp h2
    exact ⟨by rw [w304552]; exact h1, A2, w047994, w260135⟩
  · have w342414 : v881710 w b = n746359 w b := by
      refine le_antisymm w293733 ?_
      have h := not_lt.mp hem
      unfold e721402 at h
      rw [le_div_iff₀ hN, one_mul] at h
      exact h
    have w875355 : w066881 w b = n746359 w b := by
      have h := hR.1
      unfold e721402 at h
      rw [w146908] at h
      exact (div_eq_one_iff_eq hN.ne').mp h
    have hnn : max (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) < w504903 D w b := by
      have h := hR.2.2.1
      unfold o153732 f670928 at h
      exact (div_lt_div_iff_of_pos_right (pow_pos hN 2)).mp h
    have w047994 := lt_of_le_of_lt (le_max_left _ _) hnn
    have w260135 := lt_of_le_of_lt (le_max_right _ _) hnn
    rw [w342414, w875355]
    exact ⟨mul_lt_mul_of_pos_left w047994 hN, mul_lt_mul_of_pos_left w260135 hN, w047994, w260135⟩

theorem w450672 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} (hs : w897359 D a)
    (s : Bool) (hR : w022940 D w δ (v992182 s a)) :
    w066881 w a * w (v132842 D a 0 1) < v881710 w a * w504903 D w a ∧ v881710 w a * w (v132842 D a 2 3) < w066881 w a * w504903 D w a ∧
    w (v132842 D a 0 1) < w504903 D w a ∧ w (v132842 D a 2 3) < w504903 D w a := by
  cases s
  · exact w755921 w δ hs.eq hs.ne (w316143 w hs) hR
  · have he : w023256 a 0 ^ 8 + w023256 a 3 ^ 8 = w023256 a 1 ^ 8 + w023256 a 2 ^ 8 := by
      show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination -hs.eq
    have w713276 : ∀ i, w023256 a i ≠ 0 := by
      intro i
      rcases w850245 i with rfl | rfl | rfl | rfl <;> exact hs.ne _
    have hT : 0 < w504903 D w (w023256 a) := by rw [w644190]; exact w316143 w hs
    have h := w755921 w δ he w713276 hT hR
    rw [w644190] at h
    exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

end w219236

namespace w219236

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w333676 (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    w (a i) ≤ v881710 w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem w796306 (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    w (a i) ≤ w066881 w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem w541429 (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (v132842 D a j i) = w (v132842 D a i j) := by
  rw [w426264 a i j, Valuation.map_neg]

theorem w057998 (w : Valuation F Γ) {a : Fin 4 → F} (w713276 : ∀ i, a i ≠ 0) (hT : 0 < w504903 D w a)
    (A1 : w066881 w a * w (v132842 D a 0 1) < v881710 w a * w504903 D w a)
    (A2 : v881710 w a * w (v132842 D a 2 3) < w066881 w a * w504903 D w a)
    (w047994 : w (v132842 D a 0 1) < w504903 D w a) (w260135 : w (v132842 D a 2 3) < w504903 D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = v881710 w a)
    (hxl : w (a l) = w066881 w a) : w504903 D w a = w (v132842 D a k l) := by
  have hm1 : 0 < v881710 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (w713276 0)) (le_max_left _ _)
  have w304552 : 0 < w066881 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (w713276 2)) (le_max_left _ _)
  have hp1 : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
      w (v132842 D a i j) ≤ w (v132842 D a 0 1) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [w408769]
    · exact le_rfl
    · rw [w541429 w a 0 1]
    · simp [w408769]
  have hp2 : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
      w (v132842 D a i j) ≤ w (v132842 D a 2 3) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [w408769]
    · exact le_rfl
    · rw [w541429 w a 2 3]
    · simp [w408769]
  have hc : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      w (v132842 D a i j) ≤ w (v132842 D a k l) ∨ w (v132842 D a i j) < w504903 D w a := by
    intro i j hi hj
    have s1 : v881710 w a * w (v132842 D a i j) ≤ v881710 w a * w (v132842 D a k j) ∨
        v881710 w a * w (v132842 D a i j) ≤ w066881 w a * w (v132842 D a 0 1) := by
      have w573381 := w.map_sub (a i * v132842 D a k j) (a j * v132842 D a k i)
      rw [← w349835 a i j k, map_mul, map_mul, map_mul, hxk] at w573381
      rcases le_max_iff.mp w573381 with h | h
      · exact Or.inl (h.trans (mul_le_mul' (w333676 w a hi) le_rfl))
      · exact Or.inr (h.trans (mul_le_mul' (w796306 w a hj) (hp1 k i hk hi)))
    have s2 : w066881 w a * w (v132842 D a k j) ≤ v881710 w a * w (v132842 D a 2 3) ∨
        w066881 w a * w (v132842 D a k j) ≤ w066881 w a * w (v132842 D a k l) := by
      have w573381 := w.map_sub (a k * v132842 D a l j) (a j * v132842 D a l k)
      rw [← w349835 a k j l, map_mul, map_mul, map_mul, hxl, hxk] at w573381
      rcases le_max_iff.mp w573381 with h | h
      · exact Or.inl (h.trans (mul_le_mul' le_rfl (hp2 l j hl hj)))
      · refine Or.inr (h.trans (mul_le_mul' (w796306 w a hj) ?_))
        rw [w541429 w a k l]
    rcases s1 with s1 | s1
    · rcases s2 with s2 | s2
      · right
        have h3 : w (v132842 D a k j) < w504903 D w a :=
          (mul_lt_mul_iff_of_pos_left w304552).mp (s2.trans_lt A2)
        exact (mul_lt_mul_iff_of_pos_left hm1).mp
          (s1.trans_lt (mul_lt_mul_of_pos_left h3 hm1))
      · left
        have h3 : w (v132842 D a k j) ≤ w (v132842 D a k l) := le_of_mul_le_mul_left s2 w304552
        exact le_of_mul_le_mul_left (s1.trans (mul_le_mul' le_rfl h3)) hm1
    · right
      exact (mul_lt_mul_iff_of_pos_left hm1).mp (s1.trans_lt A1)
  have hc' : ∀ i j : Fin 4, (j = 0 ∨ j = 1) → (i = 2 ∨ i = 3) →
      w (v132842 D a i j) ≤ w (v132842 D a k l) ∨ w (v132842 D a i j) < w504903 D w a := by
    intro i j hj hi
    rw [w541429 w a j i]
    exact hc j i hj hi
  have w264725 : ∀ i j : Fin 4, w (v132842 D a i j) ≤ w (v132842 D a k l) ∨ w (v132842 D a i j) < w504903 D w a := by
    intro i j
    rcases w850245 i with rfl | rfl | rfl | rfl <;> rcases w850245 j with rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (by rw [w408769, map_zero]; exact zero_le)
      | exact Or.inr w047994
      | exact Or.inr (by rw [w541429 w a 0 1]; exact w047994)
      | exact Or.inr w260135
      | exact Or.inr (by rw [w541429 w a 2 3]; exact w260135)
      | exact hc _ _ (by decide) (by decide)
      | exact hc' _ _ (by decide) (by decide)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
  have hq' : w504903 D w a = w (v132842 D a q.1 q.2) := hq
  refine le_antisymm ?_ (w527584 w a k l)
  rcases w264725 q.1 q.2 with h | h
  · rw [hq']; exact h
  · rw [← hq'] at h; exact absurd h (lt_irrefl _)

theorem w401607 (w : Valuation F Γ) {a : Fin 4 → F} (hs : w897359 D a)
    (A1 : w066881 w a * w (v132842 D a 0 1) < v881710 w a * w504903 D w a)
    (A2 : v881710 w a * w (v132842 D a 2 3) < w066881 w a * w504903 D w a)
    (w047994 : w (v132842 D a 0 1) < w504903 D w a) (w260135 : w (v132842 D a 2 3) < w504903 D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = v881710 w a)
    (hxl : w (a l) = w066881 w a) : v688224 D w a = w (w797567 D a k l) := by
  rw [w100984 w a hs.ne, w797567, Valuation.map_div, map_mul, hxk, hxl,
    w057998 w hs.ne (w316143 w hs) A1 A2 w047994 w260135 k l hk hl hxk hxl]

def w219224 (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 0) ≤ w (a 1) then 1 else 0

def w446746 (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 2) ≤ w (a 3) then 3 else 2

theorem w765156 (w : Valuation F Γ) (a : Fin 4 → F) :
    (w219224 w a = 0 ∨ w219224 w a = 1) ∧ w (a (w219224 w a)) = v881710 w a := by
  unfold w219224 v881710
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem w957388 (w : Valuation F Γ) (a : Fin 4 → F) :
    (w446746 w a = 2 ∨ w446746 w a = 3) ∧ w (a (w446746 w a)) = w066881 w a := by
  unfold w446746 w066881
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem w591643 {a : Fin 4 → F} (hs : w897359 D a) {k l : Fin 4} (hk : k = 0 ∨ k = 1)
    (hl : l = 2 ∨ l = 3) : w797567 D a k l ≠ 0 := by
  have w794563 : k ≠ l := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> decide
  exact div_ne_zero (hs.w727026 k l w794563) (mul_ne_zero (hs.ne k) (hs.ne l))

theorem w448147 (w : Valuation F Γ) {a : Fin 4 → F} (hs : w897359 D a)
    (A1 : w066881 w a * w (v132842 D a 0 1) < v881710 w a * w504903 D w a)
    (A2 : v881710 w a * w (v132842 D a 2 3) < w066881 w a * w504903 D w a)
    (w047994 : w (v132842 D a 0 1) < w504903 D w a) (w260135 : w (v132842 D a 2 3) < w504903 D w a)
    (w450000 w456038 w702372 : Fin 4) (w532320 : w450000 = 0 ∨ w450000 = 1) (w578897 : w456038 = 0 ∨ w456038 = 1) (w308160 : w702372 = 2 ∨ w702372 = 3)
    (hx0 : w (a w450000) = v881710 w a) (hx1 : w (a w456038) = v881710 w a) (hxl : w (a w702372) = w066881 w a) :
    w (w797567 D a w450000 w456038) < w (w797567 D a w450000 w702372) := by
  have hpos : 0 < w (w797567 D a w450000 w702372) := (Valuation.pos_iff w).mpr (w591643 hs w532320 w308160)
  have hm1 : 0 < v881710 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have w304552 : 0 < w066881 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (w797567 D a w450000 w702372) = w504903 D w a / (v881710 w a * w066881 w a) := by
    rw [← w401607 w hs A1 A2 w047994 w260135 w450000 w702372 w532320 w308160 hx0 hxl, w100984 w a hs.ne]
  have w137697 : w (v132842 D a 0 1) / (v881710 w a * v881710 w a) < w504903 D w a / (v881710 w a * w066881 w a) := by
    rw [div_lt_div_iff₀ (mul_pos hm1 hm1) (mul_pos hm1 w304552)]
    have h := mul_lt_mul_of_pos_left A1 hm1
    calc w (v132842 D a 0 1) * (v881710 w a * w066881 w a) = v881710 w a * (w066881 w a * w (v132842 D a 0 1)) := by ac_rfl
      _ < v881710 w a * (v881710 w a * w504903 D w a) := h
      _ = w504903 D w a * (v881710 w a * v881710 w a) := by ac_rfl
  rcases w532320 with rfl | rfl <;> rcases w578897 with rfl | rfl
  · simp only [w797567, w408769, zero_div, map_zero]; exact hpos
  · rw [w797567, Valuation.map_div, map_mul, hx0, hx1, hr]; exact w137697
  · rw [w797567, Valuation.map_div, map_mul, hx0, hx1, hr, w541429 w a 0 1]; exact w137697
  · simp only [w797567, w408769, zero_div, map_zero]; exact hpos

theorem w734900 (w : Valuation F Γ) {a : Fin 4 → F} (hs : w897359 D a)
    (A1 : w066881 w a * w (v132842 D a 0 1) < v881710 w a * w504903 D w a)
    (A2 : v881710 w a * w (v132842 D a 2 3) < w066881 w a * w504903 D w a)
    (w047994 : w (v132842 D a 0 1) < w504903 D w a) (w260135 : w (v132842 D a 2 3) < w504903 D w a)
    (w450000 w702372 l1 : Fin 4) (w532320 : w450000 = 0 ∨ w450000 = 1) (w308160 : w702372 = 2 ∨ w702372 = 3) (w239942 : l1 = 2 ∨ l1 = 3)
    (hx0 : w (a w450000) = v881710 w a) (hy0 : w (a w702372) = w066881 w a) (hy1 : w (a l1) = w066881 w a) :
    w (w797567 D a w702372 l1) < w (w797567 D a w450000 w702372) := by
  have hpos : 0 < w (w797567 D a w450000 w702372) := (Valuation.pos_iff w).mpr (w591643 hs w532320 w308160)
  have hm1 : 0 < v881710 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have w304552 : 0 < w066881 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (w797567 D a w450000 w702372) = w504903 D w a / (v881710 w a * w066881 w a) := by
    rw [← w401607 w hs A1 A2 w047994 w260135 w450000 w702372 w532320 w308160 hx0 hy0, w100984 w a hs.ne]
  have w137697 : w (v132842 D a 2 3) / (w066881 w a * w066881 w a) < w504903 D w a / (v881710 w a * w066881 w a) := by
    rw [div_lt_div_iff₀ (mul_pos w304552 w304552) (mul_pos hm1 w304552)]
    have h := mul_lt_mul_of_pos_left A2 w304552
    calc w (v132842 D a 2 3) * (v881710 w a * w066881 w a) = w066881 w a * (v881710 w a * w (v132842 D a 2 3)) := by ac_rfl
      _ < w066881 w a * (w066881 w a * w504903 D w a) := h
      _ = w504903 D w a * (w066881 w a * w066881 w a) := by ac_rfl
  rcases w308160 with rfl | rfl <;> rcases w239942 with rfl | rfl
  · simp only [w797567, w408769, zero_div, map_zero]; exact hpos
  · rw [w797567, Valuation.map_div, map_mul, hy0, hy1, hr]; exact w137697
  · rw [w797567, Valuation.map_div, map_mul, hy0, hy1, hr, w541429 w a 2 3]; exact w137697
  · simp only [w797567, w408769, zero_div, map_zero]; exact hpos

end w219236

namespace w219236

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w372509 (S : v895175 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.w579066 (a (w219224 (S.w d) a)) = v881710 S.w579066 a := by
  obtain ⟨hk, hxk⟩ := w765156 S.w579066 a
  obtain ⟨hk', w051675⟩ := w765156 (S.w d) a
  refine le_antisymm (w333676 S.w579066 a hk') (not_lt.mp fun hlt => ?_)
  rw [← hxk] at hlt
  have h := w899637 S hlt d
  rw [w051675] at h
  exact absurd (w333676 (S.w d) a hk) (not_le.mpr h)

theorem w995753 (S : v895175 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.w579066 (a (w446746 (S.w d) a)) = w066881 S.w579066 a := by
  obtain ⟨hl, hxl⟩ := w957388 S.w579066 a
  obtain ⟨hl', w065921⟩ := w957388 (S.w d) a
  refine le_antisymm (w796306 S.w579066 a hl') (not_lt.mp fun hlt => ?_)
  rw [← hxl] at hlt
  have h := w899637 S hlt d
  rw [w065921] at h
  exact absurd (w796306 (S.w d) a hl) (not_le.mpr h)

end w219236

theorem w219236 : v930451 w983617 := by
  intro _ _ _ K F _ _ _ _ _ D S a z X _ hs hF hmax
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨_, _, ⟨⟨s, hR, _⟩, _⟩, _⟩ := hF
  obtain ⟨A1, A2, w047994, w260135⟩ := w219236.w450672 S.w579066 S.δ0 hs s hR
  obtain ⟨hk, hxk⟩ := w219236.w765156 S.w579066 a
  obtain ⟨hl, hxl⟩ := w219236.w957388 S.w579066 a
  have hg0 := w219236.w591643 hs hk hl
  have hw0 : v688224 D S.w579066 a =
      S.w579066 (w219236.w797567 D a (w219236.w219224 S.w579066 a) (w219236.w446746 S.w579066 a)) :=
    w219236.w401607 S.w579066 hs A1 A2 w047994 w260135 _ _ hk hl hxk hxl
  have w036682 : ∀ d, S.w d (w219236.w797567 D a (w219236.w219224 S.w579066 a) (w219236.w446746 S.w579066 a)) ≤
      v688224 D (S.w d) a := by
    intro d
    obtain ⟨hk', w051675⟩ := w219236.w765156 (S.w d) a
    obtain ⟨hl', w065921⟩ := w219236.w957388 (S.w d) a
    have hm1 : 0 < w219236.v881710 (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 0)) (le_max_left _ _)
    have w304552 : 0 < w219236.w066881 (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 2)) (le_max_left _ _)
    have h1 : S.w d (w219236.w797567 D a (w219236.w219224 (S.w d) a) (w219236.w446746 (S.w d) a)) ≤
        v688224 D (S.w d) a := by
      rw [w219236.w100984 _ _ hs.ne, w219236.w797567, Valuation.map_div, map_mul, w051675, w065921]
      exact (div_le_div_iff_of_pos_right (mul_pos hm1 w304552)).mpr (w219236.w527584 _ _ _ _)
    refine le_of_eq_of_le ?_ h1
    apply Valuation.map_eq_of_sub_lt
    rw [w219236.w283568 a hs.ne]
    refine lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt ?_ ?_)
    · exact w219236.w899637 S (w219236.w734900 S.w579066 hs A1 A2 w047994 w260135 _ _ _ hk' hl' hl
        (w219236.w372509 S a d) (w219236.w995753 S a d) hxl) d
    · exact w219236.w899637 S (w219236.w448147 S.w579066 hs A1 A2 w047994 w260135 _ _ _ hk' hk hl'
        (w219236.w372509 S a d) hxk (w219236.w995753 S a d)) d
  have w088828 : ∀ d, w875373 (S.w d (w219236.w797567 D a (w219236.w219224 S.w579066 a)
      (w219236.w446746 S.w579066 a))) = 0 := by
    have hnn : ∀ d, 0 ≤ w875373 (S.w d (w219236.w797567 D a (w219236.w219224 S.w579066 a)
        (w219236.w446746 S.w579066 a))) :=
      fun d => w219236.w383959 S hg0 d ((w036682 d).trans ((hmax d).trans hw0.le))
    intro d
    exact w219236.v367859 _ (S.fin _) (S.sum _) hnn d
  have heq : ∀ d, S.w d (w219236.w797567 D a (w219236.w219224 S.w579066 a) (w219236.w446746 S.w579066 a)) =
      S.w579066 (w219236.w797567 D a (w219236.w219224 S.w579066 a) (w219236.w446746 S.w579066 a)) :=
    fun d => w219236.w083477 S hg0 d (w088828 d)
  refine ⟨rfl, fun d => le_antisymm (hmax d) ?_, ?_⟩
  · rw [hw0, ← heq d]
    exact w036682 d
  intro w254759 h23
  have w568829 : w219236.w219224 S.w579066 a = 1 := by
    unfold w219236.w219224
    rw [if_pos w254759.le]
  have el : w219236.w446746 S.w579066 a = 3 := by
    unfold w219236.w446746
    rw [if_pos h23.le]
  rw [w568829, el] at heq hg0
  obtain ⟨c, hc⟩ := S.scale (w219236.w797567 D a 1 3)
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact hg0 ((Valuation.zero_iff _).mp hc)
  have w138999 : S.w579066 (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hcd : ∀ d, S.w d (algebraMap K F c) = S.w579066 (algebraMap K F c) :=
    fun d => w219236.w083477 S hc0 d (S.const d c)
  have hreg : ∀ d, S.w d (w219236.w797567 D a 1 3 / algebraMap K F c) ≤ 1 := by
    intro d
    rw [Valuation.map_div, heq d, hcd d, hc, div_self w138999]
  obtain ⟨c', hc'⟩ := S.regular _ hreg
  have w420040 : S.w579066 (w219236.w797567 D a 1 3 / algebraMap K F c) = 1 := by
    rw [Valuation.map_div, hc, div_self w138999]
  have w265974 : S.w579066 (algebraMap K F c') = 1 := by
    rw [← w420040]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, w420040]
    exact hc'
  refine ⟨-(c * c'), ?_⟩
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have e : lam D a - algebraMap K F (-(c * c')) =
      -(algebraMap K F c * (w219236.w797567 D a 1 3 / algebraMap K F c - algebraMap K F c')) := by
    unfold lam w219236.w797567
    rw [w219236.w426264 a 1 3, map_neg, map_mul]
    field_simp
    ring
  rw [e]
  simp only [Valuation.map_neg, map_neg, map_mul, w265974, mul_one]
  calc S.w579066 (algebraMap K F c) * S.w579066 (w219236.w797567 D a 1 3 / algebraMap K F c -
        algebraMap K F c') < S.w579066 (algebraMap K F c) * 1 :=
        mul_lt_mul_of_pos_left hc' (zero_lt_iff.mpr w138999)
    _ = S.w579066 (algebraMap K F c) := mul_one _

end w439130.w376741
