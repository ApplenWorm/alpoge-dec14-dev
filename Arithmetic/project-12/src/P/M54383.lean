import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w395085

def mk (a : ℝ) (b : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (a, b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w968866 {x : Γ} (hx : x ≠ 0) : x = mk (w553964 x) (-w875373 x) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, w553964, w875373]

theorem w270189 (a : ℝ) (b : ℤ) : mk a b ≠ 0 := WithZero.coe_ne_zero

theorem v935861 (a a' : ℝ) (b b' : ℤ) : mk a b * mk a' b' = mk (a + a') (b + b') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem w104479 (a : ℝ) (b : ℤ) : (mk a b)⁻¹ = mk (-a) (-b) := by
  simp [mk]; rfl

theorem w318744 (a : ℝ) (b : ℤ) : w875373 (mk a b) = -b := by simp [mk, w875373]
theorem w857264 (a : ℝ) (b : ℤ) : w553964 (mk a b) = a := by simp [mk, w553964]

theorem w557184 (a a' : ℝ) (b b' : ℤ) : mk a b ≤ mk a' b' ↔ a < a' ∨ (a = a' ∧ b ≤ b') := by
  simp only [mk, WithZero.coe_le_coe]
  exact Prod.Lex.le_iff

theorem v769813 : (1 : Γ) = mk 0 0 := by simp [mk]; rfl

theorem w291038 : w875373 1 = 0 := by rw [v769813, w318744]; rfl
theorem w094607 : w553964 1 = 0 := by rw [v769813, w857264]

theorem w295601 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x * y) = w875373 x + w875373 y := by
  rw [w968866 hx, w968866 hy, v935861, w318744, w318744, w318744]; ring

theorem w234412 {x : Γ} (hx : x ≠ 0) : w875373 x⁻¹ = -w875373 x := by
  rw [w968866 hx, w104479, w318744, w318744]

theorem w752792 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x / y) = w875373 x - w875373 y := by
  rw [div_eq_mul_inv, w295601 hx (inv_ne_zero hy), w234412 hy]; ring

theorem w650837 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w875373 (x ^ n) = n * w875373 x := by
  induction n with
  | zero => simp [w291038]
  | succ n ih => rw [pow_succ, w295601 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem w898257 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, f i ≠ 0) :
    w875373 (∏ i ∈ s, f i) = ∑ i ∈ s, w875373 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [w291038]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, w295601 (hf a) (Finset.prod_ne_zero_iff.mpr
      fun i _ => hf i), ih]

theorem v171196 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y ≤ w875373 x) := by
  conv_lhs => rw [w968866 hx, w968866 hy]
  rw [w557184]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;>
    first | exact Or.inl h | exact Or.inr ⟨h1, by omega⟩

theorem v599491 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y < w875373 x) := by
  rw [← not_le, v171196 hy hx]
  constructor
  · intro h
    rcases lt_trichotomy (w553964 x) (w553964 y) with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by by_contra h2; exact h (Or.inr ⟨h1.symm, by omega⟩)⟩
    · exact absurd (Or.inl h1) h
  · rintro (h | ⟨h1, h2⟩) (h' | ⟨w860464, h2'⟩) <;> linarith

end w395085

namespace w395085

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)

theorem w917516 {g : F} (hg : g ≠ 0) : S.w579066 g = mk (w553964 (S.w579066 g)) 0 := by
  conv_lhs => rw [w968866 ((Valuation.ne_zero_iff _).mpr hg)]
  rw [S.w342915]; rfl

theorem w059146 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    S.w579066 x < S.w579066 y ↔ w553964 (S.w579066 x) < w553964 (S.w579066 y) := by
  rw [v599491 ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.w342915, S.w342915]
  simp

theorem w345472 {x : F} (hx : x ≠ 0) : S.w579066 x = 1 ↔ w553964 (S.w579066 x) = 0 := by
  constructor
  · intro h; rw [h, w094607]
  · intro h; rw [w917516 S hx, h, v769813]

theorem w992195 {x y : F} (h : S.w579066 x < S.w579066 y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx; rw [map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  rw [w059146 S hx hy] at h
  rw [v599491 ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.size, S.size]
  exact Or.inl h

theorem w777057 {x y : F} (h : S.w579066 (x - y) < S.w579066 y) (d : S.Dir) :
    w875373 (S.w d x) = w875373 (S.w d y) := by
  have := w992195 S h d
  rw [Valuation.map_eq_of_sub_lt (S.w d) this]

theorem w949177 {g : F} (hg : S.w579066 g = 1) (d : S.Dir) : S.w d g ≤ 1 ↔ 0 ≤ w875373 (S.w d g) := by
  have w586492 : g ≠ 0 := by rintro rfl; simp at hg
  rw [v171196 ((Valuation.ne_zero_iff _).mpr w586492) one_ne_zero, w291038, w094607, S.size, hg, w094607]
  simp

theorem w261519 {g : F} (hg : S.w579066 g = 1) (d : S.Dir) : S.w d g < 1 ↔ 0 < w875373 (S.w d g) := by
  have w586492 : g ≠ 0 := by rintro rfl; simp at hg
  rw [v599491 ((Valuation.ne_zero_iff _).mpr w586492) one_ne_zero, w291038, w094607, S.size, hg, w094607]
  simp

theorem w139519 {c : K} (hc : S.w579066 (algebraMap K F c) ≤ 1) (d : S.Dir) :
    S.w d (algebraMap K F c) ≤ 1 := by
  by_cases c0 : c = 0
  · simp [c0]
  have h0 : algebraMap K F c ≠ 0 := by simpa using c0
  have hc' : w553964 (S.w579066 (algebraMap K F c)) ≤ 0 := by
    rw [v171196 ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, w094607] at hc
    rcases hc with h | h
    · exact h.le
    · exact h.1.le
  rw [v171196 ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, w094607, w291038, S.size, S.const]
  rcases hc'.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem w587740 {c : K} (hc : S.w579066 (algebraMap K F c) = 1) (d : S.Dir) :
    S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by rintro h; rw [h] at hc; simp at hc
  rw [w968866 ((Valuation.ne_zero_iff _).mpr h0), S.size, S.const, hc, w094607, v769813]; rfl

theorem w809429 {g : F} (hg : S.w579066 g = 1) {d : S.Dir} (hd : w875373 (S.w d g) < 0) {c : K}
    (hc : S.w579066 (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) < S.w d g := by
  have h1 : 1 < S.w d g := by
    rw [← not_le, w949177 S hg]; omega
  exact lt_of_le_of_lt (w139519 S hc d) h1

end w395085

namespace w395085

theorem v705769 (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (hk : ∀ i, 0 < k i) (hl : 0 < l) (X : Prop)
    (o w647082 : ℤ) (w354858 : Fin r → ℤ) (w937357 : o < 0 → ∀ i, w354858 i = o) (hnon : 0 ≤ o → ∀ i, 0 ≤ w354858 i)
    (huniq : ∀ i j, 0 < w354858 i → 0 < w354858 j → i = j) (c1 : o - 1 ≤ w647082) (c2 : 0 ≤ o → 0 ≤ w647082)
    (w915672 : X → o ≤ w647082) (w013069 : ∀ i, w354858 i - 1 ≤ w647082) (w785444 : X → ∀ i, w354858 i ≤ w647082)
    (w269440 : ¬X → (o < 0 → (l : ℤ) ∣ o) ∧ ∀ i, 0 < w354858 i → (k i : ℤ) ∣ w354858 i) :
    ((r : ℚ) - 1) * ((max 0 (-o) : ℤ) : ℚ) - ((max 0 (-o) : ℤ) : ℚ) / l -
      ∑ i, ((max 0 (w354858 i) : ℤ) : ℚ) / k i ≤ ((w647082 - ∑ i, w354858 i : ℤ) : ℚ) := by
  have hlq : (0 : ℚ) < l := by exact_mod_cast hl
  rcases lt_or_ge o 0 with ho | ho
  · have w642795 := w937357 ho
    have w512847 : ∀ i, ((max 0 (w354858 i) : ℤ) : ℚ) / k i = 0 := fun i => by
      rw [w642795 i, max_eq_left ho.le]; simp
    rw [Finset.sum_eq_zero (fun i _ => w512847 i)]
    simp only [w642795, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [max_eq_right (by omega)]
    push_cast
    by_cases hX : X
    · have := w915672 hX
      have : (0 : ℚ) ≤ (-(o : ℚ)) / l :=
        div_nonneg (by exact_mod_cast (by omega : (0:ℤ) ≤ -o)) hlq.le
      have : (o : ℚ) ≤ w647082 := by exact_mod_cast w915672 hX
      nlinarith
    · have hd := (w269440 hX).1 ho
      have hle : (l : ℤ) ≤ -o := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr hd)
      have : (1 : ℚ) ≤ (-(o : ℚ)) / l := by
        rw [le_div_iff₀ hlq, one_mul]; exact_mod_cast hle
      have : (o : ℚ) - 1 ≤ w647082 := by exact_mod_cast c1
      nlinarith
  · rw [max_eq_left (by omega)]
    simp only [Int.cast_zero, mul_zero, zero_div, zero_sub]
    by_cases hex : ∃ i, 0 < w354858 i
    · obtain ⟨i, hi⟩ := hex
      have hj : ∀ j, j ≠ i → w354858 j = 0 := fun j hji => by
        have := hnon ho j
        by_contra h0
        exact hji (huniq j i (by omega) hi)
      have hs : ∑ j, w354858 j = w354858 i := Finset.sum_eq_single i (fun j _ hji => hj j hji) (by simp)
      have hs' : ∑ j, ((max 0 (w354858 j) : ℤ) : ℚ) / k j = (w354858 i : ℚ) / k i := by
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji]; simp) (by simp),
          max_eq_right hi.le]
      rw [hs, hs']
      have w649193 : (0 : ℚ) < k i := by exact_mod_cast hk i
      push_cast
      by_cases hX : X
      · have : (w354858 i : ℚ) ≤ w647082 := by exact_mod_cast w785444 hX i
        have : (0 : ℚ) ≤ (w354858 i : ℚ) /      k i := div_nonneg (by exact_mod_cast hi.le) w649193.le
        linarith
      · have hd := (w269440 hX).2 i hi
        have hle : (k i : ℤ) ≤ w354858 i := Int.le_of_dvd hi hd
        have : (1 : ℚ) ≤ (w354858 i : ℚ) / k i := by
          rw [le_div_iff₀ w649193, one_mul]; exact_mod_cast hle
        have : (w354858 i : ℚ) - 1 ≤ w647082 := by exact_mod_cast w013069 i
        linarith
    · push Not at hex
      have h0 : ∀ i, w354858 i = 0 := fun i => le_antisymm (hex i) (hnon ho i)
      simp only [h0, max_self, Int.cast_zero, zero_div, Finset.sum_const_zero, sub_zero, neg_zero]
      exact_mod_cast c2 ho

end w395085

namespace w395085

theorem w060921 {Dir : Type} (s : Finset Dir) (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (P H : Dir → ℚ)
    (Z : Fin r → Dir → ℚ) (hP : ∀ d, 0 ≤ P d) (d0 : Dir) (w579870 : d0 ∈ s) (hP0 : 0 < P d0)
    (hH : ∑ d ∈ s, H d = 0) (w512847 : ∀ i, ∑ d ∈ s, Z i d = ∑ d ∈ s, P d)
    (w167635 : ∀ d, ((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i ≤ H d) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  set N := ∑ d ∈ s, P d with hN
  have w128625 : 0 < N := lt_of_lt_of_le hP0 (Finset.single_le_sum (fun d _ => hP d) w579870)
  have E : ∑ d ∈ s, (((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i) =
      N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) := by
    have h1 : ∑ d ∈ s, ((r : ℚ) - 1) * P d = ((r : ℚ) - 1) * N := (Finset.mul_sum _ _ _).symm
    have h2 : ∑ d ∈ s, P d / l = N / l := (Finset.sum_div _ _ _).symm
    have h3 : ∑ d ∈ s, ∑ i, Z i d / k i = ∑ i, N / k i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_div, w512847]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, h3]
    have h4 : N * ∑ i, (1 : ℚ) / k i = ∑ i, N / k i := by
      rw [Finset.mul_sum]; simp only [mul_one_div]
    linear_combination h4
  have hle : N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) ≤ 0 := by
    rw [← E, ← hH]; exact Finset.sum_le_sum fun d _ => w167635 d
  by_contra hq
  have : 0 < (r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i := by linarith
  have := mul_pos w128625 this
  linarith

end w395085

namespace w395085

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)

def w088801 (X : Set S.Dir) (t : F) : Prop := w198150 S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.w579066 (D g * t) = S.w579066 g * S.w579066 (D t) →
    ∀ d, w875373 (S.w d g) - 1 ≤ w875373 (S.w d (D g)) ∧ (0 ≤ w875373 (S.w d g) → 0 ≤ w875373 (S.w d (D g))) ∧
      (d ∈ X → w875373 (S.w d g) ≤ w875373 (S.w d (D g)))

theorem w752697 {g : F} (hg : S.w579066 g = 1) {d0 : S.Dir} (w579870 : w875373 (S.w d0 g) < 0) {c : K}
    (hc : S.w579066 (algebraMap K F c) ≤ 1) : S.w579066 (g - algebraMap K F c) = 1 := by
  have e : S.w d0 (g - algebraMap K F c) = S.w d0 g := by
    apply Valuation.map_eq_of_sub_lt
    rw [show g - algebraMap K F c - g = -algebraMap K F c by ring, Valuation.map_neg]
    exact w809429 S hg w579870 hc
  have w586492 : S.w d0 g ≠ 0 := by
    intro h0; rw [h0, w875373] at w579870; simp at w579870
  have h0 : g - algebraMap K F c ≠ 0 := by
    intro h; rw [h, map_zero] at e; exact w586492 e.symm
  rw [w345472 S h0, ← S.size d0, e, S.size, hg, w094607]

theorem v537254 (X : Set S.Dir) {t : F} (hT : w088801 S X t) {g : F} (hg : S.w579066 g = 1) {d0 : S.Dir}
    (w579870 : w875373 (S.w d0 g) < 0) {r : ℕ} (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ)
    (hk : ∀ i, Odd (k i)) (hl : Odd l)
    (hc : ∀ i, S.w579066 (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.w579066 (algebraMap K F (c i - c j)) = 1)
    (w157548 : ∀ d, d ∉ X → (w875373 (S.w d g) < 0 → (l : ℤ) ∣ w875373 (S.w d g)) ∧ ∀ i,
      0 < w875373 (S.w d (g - algebraMap K F (c i))) → (k i : ℤ) ∣ w875373 (S.w d (g - algebraMap K F (c i))))
    (w342299 : S.w579066 (D g * t) = S.w579066 g * S.w579066 (D t)) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  obtain ⟨_, ht, w802711⟩ := hT
  have w586492 : g ≠ 0 := by rintro rfl; simp at hg
  set gi : Fin r → F := fun i => g - algebraMap K F (c i) with hgi
  have w317044 : ∀ i, S.w579066 (gi i) = 1 := fun i => w752697 S hg w579870 (hc i).1
  have w641845 : ∀ i, gi i ≠ 0 := fun i h => by have := w317044 i; rw [h] at this; simp at this
  have w079870 : ∀ i, D (gi i) = D g := fun i => by simp [hgi]
  have w888382 : S.w579066 (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have w352157 : D g ≠ 0 := by
    intro h0; rw [h0, zero_mul, map_zero, hg, one_mul] at w342299; exact w888382 w342299.symm
  have cg := w802711 g w586492 w342299
  have w896749 : ∀ i d, w875373 (S.w d (gi i)) - 1 ≤ w875373 (S.w d (D g)) ∧
      (0 ≤ w875373 (S.w d (gi i)) → 0 ≤ w875373 (S.w d (D g))) ∧
      (d ∈ X → w875373 (S.w d (gi i)) ≤ w875373 (S.w d (D g))) := fun i d => by
    have := w802711 (gi i) (w641845 i) (by rw [w079870 i, w317044 i, ← hg]; exact w342299) d
    rwa [w079870 i] at this
  set h := D g / ∏ i, gi i with hh
  have w962033 : ∏ i, gi i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => w641845 i
  have h0 : h ≠ 0 := div_ne_zero w352157 w962033
  have nz : ∀ d {x : F}, x ≠ 0 → S.w d x ≠ 0 := fun d x hx => (Valuation.ne_zero_iff _).mpr hx
  have w638113 : ∀ d, w875373 (S.w d h) = w875373 (S.w d (D g)) - ∑ i, w875373 (S.w d (gi i)) := by
    intro d
    rw [hh, map_div₀, w752792 (nz d w352157) (nz d w962033), map_prod, w898257 _ _ fun i => nz d (w641845 i)]
  have pole : ∀ d, w875373 (S.w d g) < 0 → ∀ i, w875373 (S.w d (gi i)) = w875373 (S.w d g) := by
    intro d hd i
    congr 1
    apply Valuation.map_eq_of_sub_lt
    rw [show gi i - g = -algebraMap K F (c i) by simp [hgi], Valuation.map_neg]
    exact w809429 S hg hd (hc i).1
  have w238314 : ∀ d, 0 ≤ w875373 (S.w d g) → ∀ i, 0 ≤ w875373 (S.w d (gi i)) := by
    intro d hd i
    rw [← w949177 S (w317044 i)]
    have h1 := (w949177 S hg d).mpr hd
    have h2 := w139519 S (hc i).1 d
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h2)
  have uniq : ∀ d i j, 0 < w875373 (S.w d (gi i)) → 0 < w875373 (S.w d (gi j)) → i = j := by
    intro d i j hi hj
    by_contra hij
    rw [← w261519 S (w317044 i)] at hi
    rw [← w261519 S (w317044 j)] at hj
    have e : gi j - gi i = algebraMap K F (c i - c j) := by simp [hgi]
    have h3 := w587740 S ((hc i).2 j hij) d
    rw [← e] at h3
    have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hj hi)
    rw [h3] at this
    exact lt_irrefl _ this
  have kpos : ∀ i, 0 < k i := fun i => (hk i).pos
  have w000584 : 0 < l := hl.pos
  set s : Finset S.Dir := (S.fin h).toFinset ∪ (S.fin g).toFinset ∪
    Finset.univ.biUnion fun i => (S.fin (gi i)).toFinset with hs
  have hsum : ∀ x : F, (x = h ∨ x = g ∨ ∃ i, x = gi i) → ∑ d ∈ s, w875373 (S.w d x) = 0 := by
    intro x hx
    rw [← finsum_eq_sum_of_support_subset _ ?_]
    · exact S.sum x
    intro d hd
    have hd' : d ∈ {d | w875373 (S.w d x) ≠ 0} := hd
    simp only [hs, Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
      Set.iUnion_true, Set.mem_union, Set.mem_iUnion, Set.Finite.coe_toFinset]
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl (Or.inl hd')
    · exact Or.inl (Or.inr hd')
    · exact Or.inr ⟨i, hd'⟩
  have rel : ∀ d i, max 0 (w875373 (S.w d (gi i))) = w875373 (S.w d (gi i)) + max 0 (-w875373 (S.w d g)) := by
    intro d i
    rcases lt_or_ge (w875373 (S.w d g)) 0 with ho | ho
    · rw [pole d ho i]; omega
    · have := w238314 d ho i; omega
  have w388472 : d0 ∈ s := by
    simp only [hs, Finset.mem_union, Set.Finite.mem_toFinset]
    exact Or.inl (Or.inr (show w875373 (S.w d0 g) ≠ 0 by omega))
  refine w060921 s r k l (fun d => ((max 0 (-w875373 (S.w d g)) : ℤ) : ℚ)) (fun d => (w875373 (S.w d h) : ℚ))
    (fun i d => ((max 0 (w875373 (S.w d (gi i))) : ℤ) : ℚ)) (fun d => by exact_mod_cast le_max_left _ _)
    d0 w388472 (by exact_mod_cast (show 0 < max 0 (-w875373 (S.w d0 g)) by omega)) ?_ ?_ ?_
  · have := hsum h (Or.inl rfl)
    exact_mod_cast this
  · intro i
    have := hsum (gi i) (Or.inr (Or.inr ⟨i, rfl⟩))
    simp only [rel]
    push_cast
    rw [Finset.sum_add_distrib]
    have h' : ∑ d ∈ s, (w875373 (S.w d (gi i)) : ℚ) = 0 := by exact_mod_cast this
    rw [h', zero_add]
  · intro d
    have := v705769 r k l kpos w000584 (d ∈ X) (w875373 (S.w d g)) (w875373 (S.w d (D g)))
      (fun i => w875373 (S.w d (gi i))) (pole d) (w238314 d) (uniq d) (cg d).1 (cg d).2.1 (cg d).2.2
      (fun i => (w896749 i d).1) (fun hX i => (w896749 i d).2.2 hX) (fun hX => w157548 d hX)
    rw [← w638113 d] at this
    exact this

end w395085

namespace w395085

theorem w647802 {n : ℕ} (hn : Odd n) {m : ℤ} (h : (n : ℤ) ∣ 2 * m) : (n : ℤ) ∣ m :=
  (Int.isCoprime_two_right.mpr (by exact_mod_cast hn.natCast)).dvd_of_dvd_mul_left h

theorem w999960 {x : Γ} (h : x ^ 2 ≤ 1) : x ≤ 1 := by
  by_contra h1
  have h1 : 1 < x := lt_of_not_ge h1
  have : 1 * x ≤ x * x := mul_le_mul_left h1.le x
  rw [one_mul, ← sq] at this
  exact absurd (lt_of_lt_of_le h1 this) (not_lt.mpr h)

theorem w136480 {x : Γ} (h : x ^ 2 = 1) : x = 1 := by
  refine le_antisymm (w999960 h.le) ?_
  by_contra h1
  have h1 : x < 1 := lt_of_not_ge h1
  have : x * x ≤ x * 1 := mul_le_mul_right h1.le x
  rw [mul_one, ← sq, h] at this
  exact absurd (lt_of_le_of_lt this h1) (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)

theorem w280035 : S.w579066 (2 : F) < 1 := by
  have := S.small; simpa using this

theorem w375758 {x : F} (hx : S.w579066 x ≤ 1) : S.w579066 (2 * x) < 1 := by
  rw [map_mul]
  calc S.w579066 2 * S.w579066 x ≤ S.w579066 2 * 1 := mul_le_mul_right hx _
    _ = S.w579066 2 := mul_one _
    _ < 1 := w280035 S

theorem w351926 {X : Set S.Dir} {t : F} (hT : w088801 S X t) {g : F} (hg : S.w579066 g = 1)
    (hna : S.w579066 (D g * t) ≠ S.w579066 g * S.w579066 (D t)) : ∃ a, S.w579066 (g - a ^ 2) < 1 := by
  obtain ⟨⟨⟨_, hnorm, happ⟩, w348618⟩, ht, _⟩ := hT
  obtain ⟨a, b, he⟩ := happ g
  rw [hg, mul_one] at he
  have he1 := lt_of_le_of_lt he (w280035 S)
  set e := g - a ^ 2 - t * b ^ 2 with w878028
  have hs1 : S.w579066 (a ^ 2 + t * b ^ 2) = 1 := by
    rw [← hg]; apply Valuation.map_eq_of_sub_lt
    rw [show a ^ 2 + t * b ^ 2 - g = -e by rw [w878028]; ring, Valuation.map_neg, hg]; exact he1
  rw [hnorm] at hs1
  have w158765 : S.w579066 a ^ 2 ≤ 1 := hs1 ▸ le_max_left _ _
  have hb2 : S.w579066 t * S.w579066 b ^ 2 ≤ 1 := hs1 ▸ le_max_right _ _
  have w350689 := w999960 w158765
  have w105420 : S.w579066 (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have w491909 : 0 < S.w579066 (D t) := zero_lt_iff.mpr w105420
  have w802162 : S.w579066 (t * b ^ 2) < 1 := by
    by_contra w112245
    have h1 : S.w579066 (t * b ^ 2) = 1 := by
      rw [map_mul, map_pow] at w112245 ⊢; exact le_antisymm hb2 (not_lt.mp w112245)
    apply hna
    rw [hg, one_mul]
    have w105040 : D g * t = (D e * t + 2 * a * (D a * t) + 2 * (t * b) * (D b * t)) +
        (t * b ^ 2) * D t := by
      have : g = e + a ^ 2 + t * b ^ 2 := by rw [w878028]; ring
      rw [this, map_add, map_add, Derivation.leibniz, Derivation.leibniz_pow,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul]
      ring
    rw [w105040, Valuation.map_add_eq_of_lt_right, map_mul, h1, one_mul]
    rw [map_mul, h1, one_mul]
    have w682158 : ∀ y : Γ, y ≤ S.w579066 2 * S.w579066 (D t) → y < S.w579066 (D t) := fun y hy =>
      lt_of_le_of_lt hy (by
        calc S.w579066 2 * S.w579066 (D t) < 1 * S.w579066 (D t) := mul_lt_mul_of_pos_right (w280035 S) w491909
          _ = S.w579066 (D t) := one_mul _)
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · calc S.w579066 (D e * t) ≤ S.w579066 e * S.w579066 (D t) := w348618 e
        _ < 1 * S.w579066 (D t) := mul_lt_mul_of_pos_right he1 w491909
        _ = S.w579066 (D t) := one_mul _
    · apply w682158
      rw [map_mul, map_mul]
      calc S.w579066 2 * S.w579066 a * S.w579066 (D a * t) ≤ S.w579066 2 * S.w579066 a * (S.w579066 a * S.w579066 (D t)) :=
            mul_le_mul_right (w348618 a) _
        _ = S.w579066 2 * (S.w579066 a ^ 2 * S.w579066 (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.w579066 2 * (1 * S.w579066 (D t)) := mul_le_mul_right (mul_le_mul_left w158765 _) _
        _ = S.w579066 2 * S.w579066 (D t) := by rw [one_mul]
    · apply w682158
      rw [map_mul, map_mul, map_mul]
      calc S.w579066 2 * (S.w579066 t * S.w579066 b) * S.w579066 (D b * t) ≤
            S.w579066 2 * (S.w579066 t * S.w579066 b) * (S.w579066 b * S.w579066 (D t)) := mul_le_mul_right (w348618 b) _
        _ = S.w579066 2 * ((S.w579066 t * S.w579066 b ^ 2) * S.w579066 (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.w579066 2 * (1 * S.w579066 (D t)) := mul_le_mul_right (mul_le_mul_left hb2 _) _
        _ = S.w579066 2 * S.w579066 (D t) := by rw [one_mul]
  refine ⟨a, ?_⟩
  rw [show g - a ^ 2 = e + t * b ^ 2 by rw [w878028]; ring]
  exact Valuation.map_add_lt _ he1 w802162

end w395085

namespace w395085

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)

theorem w206726 {x y : F} (hx : S.w579066 x = 1) (h : S.w579066 (x - y ^ 2) < 1) :
    S.w579066 y = 1 ∧ ∀ d, w875373 (S.w d x) = 2 * w875373 (S.w d y) := by
  have h2 : S.w579066 (y ^ 2) = 1 := by
    rw [← hx]; apply Valuation.map_eq_of_sub_lt
    rw [show y ^ 2 - x = -(x - y ^ 2) by ring, Valuation.map_neg, hx]; exact h
  have w223984 : S.w579066 y = 1 := w136480 (by rw [← map_pow]; exact h2)
  have w253539 : y ≠ 0 := by rintro rfl; simp at w223984
  refine ⟨w223984, fun d => ?_⟩
  rw [w777057 S (by rw [h2]; exact h) d, map_pow,
    w650837 ((Valuation.ne_zero_iff _).mpr w253539) 2]
  push_cast; ring

theorem w373761 {a A g : F} (hA : S.w579066 A ≤ 1) (ha : S.w579066 a ≤ 1) (hga : S.w579066 (g - a ^ 2) < 1) :
    S.w579066 (g - A ^ 2 - (a - A) ^ 2) < 1 := by
  rw [show g - A ^ 2 - (a - A) ^ 2 = (g - a ^ 2) + 2 * (A * (a - A)) by ring]
  refine Valuation.map_add_lt _ hga (w375758 S ?_)
  rw [map_mul]
  calc S.w579066 A * S.w579066 (a - A) ≤ S.w579066 A * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le ha hA)) _
    _ = S.w579066 A := mul_one _
    _ ≤ 1 := hA

theorem w355757 {B C : F} (hB : S.w579066 B ≤ 1) (hC : S.w579066 C ≤ 1) (h : S.w579066 (B ^ 2 - C ^ 2) = 1) :
    S.w579066 (B - C) = 1 := by
  apply w136480
  rw [← map_pow, ← h]
  apply Valuation.map_eq_of_sub_lt
  rw [show (B - C) ^ 2 - (B ^ 2 - C ^ 2) = 2 * (C * (C - B)) by ring, h]
  refine w375758 S ?_
  rw [map_mul]
  calc S.w579066 C * S.w579066 (C - B) ≤ S.w579066 C * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le hC hB)) _
    _ = S.w579066 C := mul_one _
    _ ≤ 1 := hC

theorem v777704 [IsAlgClosed K] (X : Set S.Dir) {t : F} (hT : w088801 S X t) {r : ℕ} (k : Fin r → ℕ)
    (l : ℕ) (hk : ∀ i, Odd (k i)) (hl : Odd l) (d0 : S.Dir) (n : ℕ) :
    ∀ (g : F) (c : Fin r → K), S.w579066 g = 1 → w875373 (S.w d0 g) = -(n : ℤ) → 0 < n →
    (∀ i, S.w579066 (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.w579066 (algebraMap K F (c i - c j)) = 1) →
    (∀ d, d ∉ X → (w875373 (S.w d g) < 0 → (l : ℤ) ∣ w875373 (S.w d g)) ∧ ∀ i,
      0 < w875373 (S.w d (g - algebraMap K F (c i))) →
        (k i : ℤ) ∣ w875373 (S.w d (g - algebraMap K F (c i)))) →
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g c hg hn w252948 hc w157548
  by_cases w342299 : S.w579066 (D g * t) = S.w579066 g * S.w579066 (D t)
  · exact v537254 S X hT hg (d0 := d0) (by omega) c k l hk hl hc w157548 w342299
  obtain ⟨a, ha⟩ := w351926 S hT hg w342299
  obtain ⟨a1, hga⟩ := w206726 S hg ha
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (c i) (n := 2) two_pos
  have w539986 : ∀ i, algebraMap K F (c i) = algebraMap K F (s i) ^ 2 := fun i => by
    rw [← hs i, map_pow]
  have hA1 : ∀ i, S.w579066 (algebraMap K F (s i)) ≤ 1 := fun i =>
    w999960 (by rw [← map_pow, ← w539986]; exact (hc i).1)
  have w783857 : ∀ i d, w875373 (S.w d (g - algebraMap K F (c i))) =
      2 * w875373 (S.w d (a - algebraMap K F (s i))) := fun i d => by
    have hu := w752697 S hg (show w875373 (S.w d0 g) < 0 by omega) (hc i).1
    rw [w539986 i] at hu ⊢
    exact (w206726 S hu (w373761 S (hA1 i) a1.le ha)).2 d
  have hm : w875373 (S.w d0 a) = -((n / 2 : ℕ) : ℤ) := by have := hga d0; omega
  have h0 := hga d0
  refine ih (n / 2) (by omega) a s a1 hm (by omega) ?_ ?_
  · intro i
    refine ⟨hA1 i, fun j hij => ?_⟩
    rw [map_sub]
    apply w355757 S (hA1 i) (hA1 j)
    rw [← w539986, ← w539986, ← map_sub]
    exact (hc i).2 j hij
  · intro d hd
    obtain ⟨h1, h2⟩ := w157548 d hd
    refine ⟨fun hneg => w647802 hl ?_, fun i hpos => w647802 (hk i) ?_⟩
    · rw [← hga d]; exact h1 (by rw [hga d]; omega)
    · rw [← w783857 i d]; exact h2 i (by rw [w783857 i d]; omega)

end w395085

theorem w395085 : w950006 := by
  intro K F _ _ _ _ _ D u _ S X g r c k l hC hg hnc hk hl hc _ w157548
  obtain ⟨t, hT⟩ := hC
  obtain ⟨d0, w579870⟩ : ∃ d0, w875373 (S.w d0 g) < 0 := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := S.regular g fun d => (w395085.w949177 S hg d).mpr (h d)
    exact hnc a ha
  exact w395085.v777704 S X hT k l hk hl d0 (-w875373 (S.w d0 g)).toNat g c hg (by omega) (by omega) hc
    w157548

end w439130.w559789
