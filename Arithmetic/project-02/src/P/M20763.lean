import P.M35447
import P.M32220

namespace w439130.w902588.w647378.w833801

open w439130.w902588 w439130.w902588.w647378

theorem w133267 {a b : ℕ} {p : ℕ × ℕ} :
    p ∈ v746011 a b ↔ (p.1 < b + 1 ∧ p.2 < a) ∧ a * p.1 + b * p.2 ≤ a * b := by
  simp [v746011, Finset.mem_filter, Finset.mem_product]

theorem w092918 {a b : ℕ} (ha : 0 < a) : (b, 0) ∈ v746011 a b := by
  rw [w133267]
  exact ⟨⟨Nat.lt_succ_self b, ha⟩, by simp⟩

theorem w156985 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {p : ℕ × ℕ} (hp : p ∈ v746011 a b) (w713276 : p ≠ (b, 0)) {v w : ℤ} (w573381 : v < 0) :
    min ((a : ℤ) * w) ((b : ℤ) * v) < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  obtain ⟨⟨-, hj⟩, hw⟩ := w133267.mp hp
  obtain ⟨i, j⟩ := p
  simp only at hj hw ⊢
  have hlt : a * i + b * j < a * b := by
    rcases lt_or_eq_of_le hw with h | h
    · exact h
    exfalso
    have hdvd : a ∣ b * j := ⟨b - i, by rw [Nat.mul_sub, ← h]; omega⟩
    have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt (hab.dvd_of_dvd_mul_left hdvd) hj
    subst hj0
    have : i = b := by
      simp only [mul_zero, add_zero] at h
      exact Nat.eq_of_mul_eq_mul_left ha h
    exact w713276 (by rw [this])
  have hlt' : (a : ℤ) * i + b * j < a * b := by exact_mod_cast hlt
  set M := min ((a : ℤ) * w) ((b : ℤ) * v) with hM
  have h1 : M ≤ a * w := min_le_left _ _
  have h2 : M ≤ b * v := min_le_right _ _
  have hbv : (b : ℤ) * v < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) w573381
  have w646646 : M < 0 := lt_of_le_of_lt h2 hbv
  have e1 : ((a : ℤ) * i) * M ≤ ((a : ℤ) * i) * (b * v) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : ((b : ℤ) * j) * M ≤ ((b : ℤ) * j) * (a * w) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have w694113 : ((a : ℤ) * b) * M < ((a : ℤ) * i + b * j) * M := mul_lt_mul_of_neg_right hlt' w646646
  have w110892 : (0 : ℤ) < a * b := by positivity
  by_contra hcon
  have w533221 := not_lt.mp hcon
  nlinarith

theorem w321315 {a b : ℕ} {p : ℕ × ℕ} (hp : p ∈ v746011 a b) {v w : ℤ}
    (w573381 : 0 ≤ v) (hw : w < 0) : (a : ℤ) * w < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  have hj : (p.2 : ℤ) < a := by exact_mod_cast (w133267.mp hp).1.2
  have hi : (0 : ℤ) ≤ (p.1 : ℤ) * v := mul_nonneg (by positivity) w573381
  nlinarith

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w892453 (hM : w458836) (P : w877358 k F) {y : F} {j : ℕ} (h : y ≠ 0 ∨ j = 0) :
    P.v121985 (y ^ j) = j * P.v121985 y := by
  rcases h with h | h
  · exact P.v182947 hM h j
  · subst h
    simp [P.v976526 hM]

theorem w407551 (hM : w458836) (hC : w620385) (P : w877358 k F) {x y : F} (hx : x ≠ 0)
    (c : k) (i j : ℕ) {n : ℤ} (hn : (y ≠ 0 ∨ j = 0) → n ≤ i * P.v121985 x + j * P.v121985 y) :
    P.v494659 n (algebraMap k F c * x ^ i * y ^ j) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  by_cases hy : y = 0 ∧ j ≠ 0
  · exact Or.inl (by simp [hy.1, zero_pow hy.2])
  have h' : y ≠ 0 ∨ j = 0 := by tauto
  have w931535 : y ^ j ≠ 0 := by
    rcases h' with h' | h'
    · exact pow_ne_zero j h'
    · simp [h']
  refine Or.inr ?_
  rw [mul_assoc, P.w107207 hM hC hc, hM k F P _ _ (pow_ne_zero i hx) w931535,
    P.v182947 hM hx, w892453 hM P h']
  exact hn h'

theorem w814134 (hM : w458836) (P : w877358 k F) {u s : F} (hu : u ≠ 0)
    (hs : P.v494659 (P.v121985 u + 1) s) : u + s ≠ 0 := by
  intro h
  have hus : u = -s := eq_neg_of_add_eq_zero_left h
  have := P.w621548 hM hs
  rw [← hus] at this
  have := (P.w428718 hu).mp this
  omega

variable {a b : ℕ} {c : ℕ × ℕ → k}

omit [w030724 k F] in
theorem w428345 (x y : F) :
    MvPolynomial.aeval ![x, y] (w284285 a b c) =
      y ^ a + ∑ p ∈ v746011 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 := by
  simp [w284285, map_sum]

theorem w256677 (h : w325526) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ v746011 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : w877358 k F) (hP : P.v121985 x < 0) : (a : ℤ) * P.v121985 y = b * P.v121985 x := by
  have hM := h.w633397
  have hC := h.w041664
  have hA := h.w252861
  by_contra w713276
  rw [← Finset.add_sum_erase _ _ (w092918 ha), pow_zero, mul_one] at heq
  dsimp only at heq
  set T := ∑ p ∈ (v746011 a b).erase (b, 0), algebraMap k F (c p) * x ^ p.1 * y ^ p.2 with hT
  have w318966 : P.v494659 (min ((a : ℤ) * P.v121985 y) ((b : ℤ) * P.v121985 x) + 1) T := by
    refine P.w479887 hA _ _ _ fun p hp => w407551 hM hC P hx _ _ _ fun _ => ?_
    exact w156985 ha hb hab (Finset.mem_of_mem_erase hp)
      (Finset.ne_of_mem_erase hp) hP
  have hcx : algebraMap k F (c (b, 0)) * x ^ b ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr hc) (pow_ne_zero _ hx)
  have w918567 : P.v121985 (algebraMap k F (c (b, 0)) * x ^ b) = b * P.v121985 x := by
    rw [P.w107207 hM hC hc, P.v182947 hM hx]
  rcases lt_or_gt_of_ne w713276 with hlt | hlt
  ·
    have hy : y ≠ 0 := by
      rintro rfl
      have := P.v511322
      rw [this] at hlt
      have : (b : ℤ) * P.v121985 x < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) hP
      omega
    have hya : P.v121985 (y ^ a) = a * P.v121985 y := P.v182947 hM hy a
    refine w814134 hM P (u := y ^ a) (s := algebraMap k F (c (b, 0)) * x ^ b + T)
      (pow_ne_zero a hy) ?_ (by linear_combination heq)
    rw [hya]
    refine hA k F P _ _ _ (Or.inr (by rw [w918567]; omega)) ?_
    rwa [min_eq_left hlt.le] at w318966
  ·
    refine w814134 hM P (s := y ^ a + T) hcx ?_ (by linear_combination heq)
    rw [w918567]
    refine hA k F P _ _ _ ?_ ?_
    · by_cases hy : y = 0
      · exact Or.inl (by simp [hy, ha.ne'])
      · exact Or.inr (by rw [P.v182947 hM hy]; omega)
    · rwa [min_eq_right hlt.le] at w318966

theorem w513330 (h : w325526) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ v746011 a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : w877358 k F) (hP : 0 ≤ P.v121985 x) : P.v494659 0 y := by
  have hM := h.w633397
  by_cases hy : y = 0
  · exact Or.inl hy
  refine Or.inr (not_lt.mp fun hw => w814134 hM P (pow_ne_zero a hy) ?_ heq)
  rw [P.v182947 hM hy]
  refine P.w479887 h.w252861 _ _ _ fun p hp => w407551 hM h.w041664 P hx _ _ _ fun _ => ?_
  have := w321315 hp hP hw
  omega

end w439130.w902588.w647378.w833801
