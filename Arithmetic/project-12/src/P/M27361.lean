import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w674163

theorem w459166 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp only [w553964, ha, hb, dite_false, WithZero.unzero_coe]
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem w513800 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : w875373 a = 0) (hb' : w875373 b = 0)
    (h : w553964 a ≤ w553964 b) : a ≤ b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp only [w553964, ha, hb, dite_false, WithZero.unzero_coe] at h
  simp only [w875373, ha, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at ha'
  simp only [w875373, hb, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at hb'
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

section Dir
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (S : v895175 2 K F D) (d : S.Dir)

theorem w187004 {x y : F} (h : S.w d x ≤ S.w d y) : S.w579066 x ≤ S.w579066 y := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h)
  have h1 := w459166 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h
  rw [S.size, S.size] at h1
  exact w513800 ((S.w579066).ne_zero_iff.mpr hx) ((S.w579066).ne_zero_iff.mpr hy) (S.w342915 x) (S.w342915 y) h1

theorem w364385 {x c a b : F} {n : ℕ}
    (h : S.w d x ≤ S.w d c * max (S.w d a) (S.w d b) ^ n) :
    S.w579066 x ≤ S.w579066 c * max (S.w579066 a) (S.w579066 b) ^ n := by
  rcases le_total (S.w d a) (S.w d b) with hab | hab
  · rw [max_eq_right hab] at h
    have e : S.w d c * S.w d b ^ n = S.w d (c * b ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := w187004 S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) n))
  · rw [max_eq_left hab] at h
    have e : S.w d c * S.w d a ^ n = S.w d (c * a ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := w187004 S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) n))

theorem w736199 {δ q : F → F} (h : w702175 (S.w d) δ q) : w702175 S.w579066 δ q where
  bound g := by
    have h1 := h.bound g
    rw [← map_pow] at h1
    rw [← map_pow]
    exact w187004 S d h1
  add g g' := w364385 S d (h.add g g')
  mul g g' := by
    have h1 := h.mul g g'
    have e : S.w d 2 * (S.w d g * S.w d g') ^ 2 = S.w d (2 * (g * g') ^ 2) := by
      rw [map_mul, map_pow, map_mul]
    rw [e] at h1
    have h2 := w187004 S d h1
    rwa [map_mul, map_pow, map_mul] at h2

end Dir

end w674163

namespace w674163

section Core
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (v : Valuation F Γ) (δ0 w930011 q0 w087246 : F → F) (φ : F)

omit [CharZero F] in
theorem v847862 : v (2 : F) ≤ 1 := by
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

theorem v143928 : 0 < v (2 : F) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr two_ne_zero)

def r (g : F) : F := (w930011 g - δ0 g - φ * D g) / 2

def w456816 (g : F) : F := w087246 g - q0 g - r D δ0 w930011 φ g ^ 2

theorem w189959 (g : F) : w930011 g = δ0 g + φ * D g + 2 * r D δ0 w930011 φ g := by
  unfold r; ring

variable {D v δ0 w930011 q0 w087246 φ}
variable (hc : ∀ g, v (w930011 g - δ0 g - φ * D g) ≤ v 2 * v g) (w085608 : w702175 v δ0 q0)
  (f1 : w702175 v w930011 w087246) (a0 : v090508 2 v δ0)
include hc

theorem v250108 (g : F) : v (r D δ0 w930011 φ g) ≤ v g := by
  have e : w930011 g - δ0 g - φ * D g = 2 * r D δ0 w930011 φ g := by unfold r; ring
  have h := hc g
  rw [e, map_mul] at h
  exact (mul_le_mul_iff_right₀ (v143928 v)).mp h

include w085608 f1

theorem w437745 (x : F) : v (w456816 D δ0 w930011 q0 w087246 φ x) ≤ v x ^ 2 := by
  unfold w456816
  refine v.map_sub_le (v.map_sub_le (f1.bound x) (w085608.bound x)) ?_
  rw [map_pow]
  exact pow_le_pow_left' (v250108 hc x) 2

include a0

theorem w679687 (x y : F) :
    v (w456816 D δ0 w930011 q0 w087246 φ (x + y) - w456816 D δ0 w930011 q0 w087246 φ x - w456816 D δ0 w930011 q0 w087246 φ y) ≤
      v 2 * max (v x) (v y) ^ 2 := by
  have hA1 := f1.add x y
  have w671926 := w085608.add x y
  have hΔ := a0.add x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : w456816 D δ0 w930011 q0 w087246 φ (x + y) - w456816 D δ0 w930011 q0 w087246 φ x - w456816 D δ0 w930011 q0 w087246 φ y =
      (w087246 (x + y) - w087246 x - w087246 y - x * y - ((w930011 (x + y) - w930011 x - w930011 y) / 2) ^ 2) -
      (q0 (x + y) - q0 x - q0 y - x * y - ((δ0 (x + y) - δ0 x - δ0 y) / 2) ^ 2) +
      (δ0 (x + y) - δ0 x - δ0 y) *
        (r D δ0 w930011 φ (x + y) - r D δ0 w930011 φ x - r D δ0 w930011 φ y) -
      2 * (r D δ0 w930011 φ x * r D δ0 w930011 φ y) -
      2 * ((r D δ0 w930011 φ (x + y) - r D δ0 w930011 φ x - r D δ0 w930011 φ y) * r D δ0 w930011 φ x) -
      2 * ((r D δ0 w930011 φ (x + y) - r D δ0 w930011 φ x - r D δ0 w930011 φ y) * r D δ0 w930011 φ y) := by
    rw [w189959 D δ0 w930011 φ (x + y), w189959 D δ0 w930011 φ x, w189959 D δ0 w930011 φ y, map_add D x y]
    unfold w456816; ring
  rw [e]
  have hx : v x ≤ max (v x) (v y) := le_max_left _ _
  have hy : v y ≤ max (v x) (v y) := le_max_right _ _
  have w593010 := (v250108 hc x).trans hx
  have w163894 := (v250108 hc y).trans hy
  have hRs := (v250108 hc (x + y)).trans (v.map_add x y)
  have hX : v (r D δ0 w930011 φ (x + y) - r D δ0 w930011 φ x - r D δ0 w930011 φ y) ≤ max (v x) (v y) :=
    v.map_sub_le (v.map_sub_le hRs w593010) w163894
  have sq' : max (v x) (v y) ^ 2 = max (v x) (v y) * max (v x) (v y) := sq _
  have h3 : v ((δ0 (x + y) - δ0 x - δ0 y) *
      (r D δ0 w930011 φ (x + y) - r D δ0 w930011 φ x - r D δ0 w930011 φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hX
  have h4 : v (2 * (r D δ0 w930011 φ x * r D δ0 w930011 φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' w593010 w163894)
  have h5 : v (2 * ((r D δ0 w930011 φ (x + y) - r D δ0 w930011 φ x - r D δ0 w930011 φ y) * r D δ0 w930011 φ x)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX w593010)
  have w911673 : v (2 * ((r D δ0 w930011 φ (x + y) - r D δ0 w930011 φ x - r D δ0 w930011 φ y) * r D δ0 w930011 φ y)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX w163894)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 w671926) h3) h4) h5) w911673

theorem w668482 (x y : F) :
    v (w456816 D δ0 w930011 q0 w087246 φ (x * y) - x ^ 2 * w456816 D δ0 w930011 q0 w087246 φ y -
      y ^ 2 * w456816 D δ0 w930011 q0 w087246 φ x) ≤ v 2 * (v x * v y) ^ 2 := by
  have hA1 := f1.mul x y
  have w671926 := w085608.mul x y
  have hΔ := a0.mul x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : w456816 D δ0 w930011 q0 w087246 φ (x * y) - x ^ 2 * w456816 D δ0 w930011 q0 w087246 φ y -
      y ^ 2 * w456816 D δ0 w930011 q0 w087246 φ x =
      (w087246 (x * y) - x ^ 2 * w087246 y - y ^ 2 * w087246 x - ((w930011 (x * y) - x * w930011 y - y * w930011 x) / 2) ^ 2) -
      (q0 (x * y) - x ^ 2 * q0 y - y ^ 2 * q0 x - ((δ0 (x * y) - x * δ0 y - y * δ0 x) / 2) ^ 2) +
      (δ0 (x * y) - x * δ0 y - y * δ0 x) *
        (r D δ0 w930011 φ (x * y) - x * r D δ0 w930011 φ y - y * r D δ0 w930011 φ x) -
      2 * ((x * y) * (r D δ0 w930011 φ x * r D δ0 w930011 φ y)) -
      2 * ((r D δ0 w930011 φ (x * y) - x * r D δ0 w930011 φ y - y * r D δ0 w930011 φ x) *
        (x * r D δ0 w930011 φ y)) -
      2 * ((r D δ0 w930011 φ (x * y) - x * r D δ0 w930011 φ y - y * r D δ0 w930011 φ x) *
        (y * r D δ0 w930011 φ x)) := by
    rw [w189959 D δ0 w930011 φ (x * y), w189959 D δ0 w930011 φ x, w189959 D δ0 w930011 φ y, D.leibniz x y,
      smul_eq_mul, smul_eq_mul]
    unfold w456816; ring
  rw [e]
  have w593010 := v250108 hc x
  have w163894 := v250108 hc y
  have hxy : v (x * r D δ0 w930011 φ y) ≤ v x * v y := by rw [map_mul]; exact mul_le_mul' le_rfl w163894
  have hyx : v (y * r D δ0 w930011 φ x) ≤ v x * v y := by
    rw [map_mul, mul_comm (v x)]; exact mul_le_mul' le_rfl w593010
  have hRs : v (r D δ0 w930011 φ (x * y)) ≤ v x * v y := (v250108 hc (x * y)).trans (map_mul v x y).le
  have hY : v (r D δ0 w930011 φ (x * y) - x * r D δ0 w930011 φ y - y * r D δ0 w930011 φ x) ≤ v x * v y :=
    v.map_sub_le (v.map_sub_le hRs hxy) hyx
  have sq' : (v x * v y) ^ 2 = (v x * v y) * (v x * v y) := sq _
  have h3 : v ((δ0 (x * y) - x * δ0 y - y * δ0 x) *
      (r D δ0 w930011 φ (x * y) - x * r D δ0 w930011 φ y - y * r D δ0 w930011 φ x)) ≤
        v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hY
  have h4 : v (2 * ((x * y) * (r D δ0 w930011 φ x * r D δ0 w930011 φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, map_mul, map_mul, sq']
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' w593010 w163894))
  have h5 : v (2 * ((r D δ0 w930011 φ (x * y) - x * r D δ0 w930011 φ y - y * r D δ0 w930011 φ x) *
      (x * r D δ0 w930011 φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hxy)
  have w911673 : v (2 * ((r D δ0 w930011 φ (x * y) - x * r D δ0 w930011 φ y - y * r D δ0 w930011 φ x) *
      (y * r D δ0 w930011 φ x))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hyx)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 w671926) h3) h4) h5) w911673

end Core

end w674163

namespace w674163

section Key
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ}

omit [Algebra K F] in
theorem w534775 {x y x' y' : F} (hx : v x ≤ v x') (hy : v y ≤ v y') : v (x * y) ≤ v (x' * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' hx hy

omit [Algebra K F] in
theorem w289024 {x y : F} (n : ℕ) (h : v x ≤ v y) : v (x ^ n) ≤ v (y ^ n) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h n

omit [Algebra K F] in
theorem w957357 (x : F) : v (2 * x) ≤ v x := by
  rw [map_mul]
  refine mul_le_of_le_one_left' ?_
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

omit [Algebra K F] in
theorem w375114 (c : Γ) {P Q : F} (hP : v P ≤ c) (hQ : v Q ≤ c) : v (2 * (P * Q)) ≤ v 2 * c ^ 2 := by
  rw [map_mul, map_mul, sq]; exact mul_le_mul' le_rfl (mul_le_mul' hP hQ)

variable (T : F → F)
  (w081924 : ∀ x y, v (T (x + y) - T x - T y) ≤ v 2 * max (v x) (v y) ^ 2)
  (hmul : ∀ x y, v (T (x * y) - x ^ 2 * T y - y ^ 2 * T x) ≤ v 2 * (v x * v y) ^ 2)
  (hle : ∀ x, v (T x) ≤ v x ^ 2) {t : F} (ht : w476491 v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t))
include w081924 hmul hle ht hB

theorem v233583 (g : F) : v (D t ^ 2 * T g - D g ^ 2 * T t) ≤ v (2 * g ^ 2 * D t ^ 2) := by
  obtain ⟨a, b, he⟩ := ht.2.2 g
  obtain ⟨e, w878028⟩ : ∃ e, e = g - a ^ 2 - t * b ^ 2 := ⟨_, rfl⟩
  have hg : g = a ^ 2 + t * b ^ 2 + e := by rw [w878028]; ring
  rw [← w878028] at he
  have h2 : v (2 : F) ≤ 1 := by
    rw [← one_add_one_eq_two]; exact v.map_add_le (by simp) (by simp)
  have w441559 : v e ≤ v g := he.trans (mul_le_of_le_one_left' h2)
  have hS : v (a ^ 2 + t * b ^ 2) ≤ v g := by
    rw [show a ^ 2 + t * b ^ 2 = g - e by rw [hg]; ring]
    exact (v.map_sub g e).trans (max_le le_rfl w441559)
  have w573381 := ht.2.1 a b
  rw [w573381] at hS
  have ha : v a ^ 2 ≤ v g := (le_max_left _ _).trans hS
  have w802162 : v t * v b ^ 2 ≤ v g := (le_max_right _ _).trans hS
  have w158765 : v (a ^ 2) ≤ v g := by rw [map_pow]; exact ha
  have w094673 : v (t * b ^ 2) ≤ v g := by rw [map_mul, map_pow]; exact w802162
  have hS2 : v (a ^ 2 + t * b ^ 2) ≤ v g := by rw [w573381]; exact max_le ha w802162
  have w926895 : v (T e) ≤ v 2 * v g ^ 2 := by
    refine (hle e).trans ?_
    rw [sq, sq, ← mul_assoc]; exact mul_le_mul' he w441559
  have E2 := (w081924 (a ^ 2 + t * b ^ 2) e).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hS2 w441559) 2))
  have w209888 := (w081924 (a ^ 2) (t * b ^ 2)).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le w158765 w094673) 2))
  have w608183 : v (2 * (a ^ 2 * T a)) ≤ v 2 * v g ^ 2 :=
    w375114 _ w158765 ((hle a).trans ha)
  have w248003 := hmul a a
  rw [← sq a, ← sq (v a)] at w248003
  have w357889 := w248003.trans (mul_le_mul' le_rfl (pow_le_pow_left' ha 2))
  have E6 : v (2 * ((t * b ^ 2) * (t * T b))) ≤ v 2 * v g ^ 2 := by
    refine w375114 _ w094673 ((w534775 le_rfl ((hle b).trans_eq (map_pow v b 2).symm)).trans w094673)
  have E7 : v (t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)) ≤ v 2 * v g ^ 2 := by
    have h7 := hmul b b
    rw [← sq b, ← sq (v b)] at h7
    rw [map_mul, map_pow]
    calc v t ^ 2 * v (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)
        ≤ v t ^ 2 * (v 2 * (v b ^ 2) ^ 2) := mul_le_mul' le_rfl h7
      _ = v 2 * (v t * v b ^ 2) ^ 2 := by rw [mul_pow, mul_left_comm]
      _ ≤ v 2 * v g ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' w802162 2)
  have E8 := hmul t (b ^ 2)
  rw [map_pow] at E8
  have w270766 := E8.trans (mul_le_mul' le_rfl (pow_le_pow_left' w802162 2))
  have hA : v (T g - (b ^ 2) ^ 2 * T t) ≤ v (2 * g ^ 2) := by
    rw [map_mul, map_pow]
    have eq : T g - (b ^ 2) ^ 2 * T t =
        T e + (T (a ^ 2 + t * b ^ 2 + e) - T (a ^ 2 + t * b ^ 2) - T e) +
        (T (a ^ 2 + t * b ^ 2) - T (a ^ 2) - T (t * b ^ 2)) + 2 * (a ^ 2 * T a) +
        (T (a ^ 2) - a ^ 2 * T a - a ^ 2 * T a) + 2 * ((t * b ^ 2) * (t * T b)) +
        t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b) +
        (T (t * b ^ 2) - t ^ 2 * T (b ^ 2) - (b ^ 2) ^ 2 * T t) := by
      rw [← hg]; ring
    rw [eq]
    exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le w926895 E2) w209888) w608183) w357889) E6) E7) w270766
  obtain ⟨Z, w634240⟩ : ∃ Z, Z = 2 * a * D a + 2 * t * b * D b + D e := ⟨_, rfl⟩
  have w105040 : D g = b ^ 2 * D t + Z := by
    rw [w634240, hg, map_add, map_add, sq, sq, D.leibniz, D.leibniz, D.leibniz]
    simp only [smul_eq_mul]; ring
  have w842139 : ∀ x, v (D x * t) ≤ v (x * D t) := fun x => (hB x).trans_eq (map_mul v x (D t)).symm
  have w512847 : v (t * Z) ≤ v (2 * (g * D t)) := by
    rw [show t * Z = 2 * (a * (D a * t)) + 2 * ((t * b) * (D b * t)) + D e * t by
      rw [w634240]; ring]
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · refine (w534775 le_rfl (w534775 le_rfl (w842139 a))).trans ?_
      rw [show a * (a * D t) = a ^ 2 * D t by ring]
      exact w534775 le_rfl (w534775 w158765 le_rfl)
    · refine (w534775 le_rfl (w534775 le_rfl (w842139 b))).trans ?_
      rw [show t * b * (b * D t) = (t * b ^ 2) * D t by ring]
      exact w534775 le_rfl (w534775 w094673 le_rfl)
    · refine (w842139 e).trans ?_
      rw [map_mul, map_mul, map_mul, ← mul_assoc]
      exact mul_le_mul' he le_rfl
  have w421401 : v (T t) ≤ v (t ^ 2) := (hle t).trans_eq (map_pow v t 2).symm
  rw [w105040]
  rw [show D t ^ 2 * T g - (b ^ 2 * D t + Z) ^ 2 * T t =
      D t ^ 2 * (T g - (b ^ 2) ^ 2 * T t) - T t * (2 * (b ^ 2 * D t * Z)) - T t * Z ^ 2 by ring]
  refine v.map_sub_le (v.map_sub_le ?_ ?_) ?_
  · refine (w534775 le_rfl hA).trans (le_of_eq ?_)
    congr 1; ring
  · refine (w534775 w421401 le_rfl).trans ?_
    rw [show t ^ 2 * (2 * (b ^ 2 * D t * Z)) = (t * b ^ 2) * (t * Z) * (2 * D t) by ring]
    refine (w534775 (w534775 w094673 w512847) le_rfl).trans ?_
    rw [show g * (2 * (g * D t)) * (2 * D t) = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (w957357 _).trans (le_of_eq ?_)
    congr 1; ring
  · refine (w534775 w421401 le_rfl).trans ?_
    rw [show t ^ 2 * Z ^ 2 = (t * Z) ^ 2 by ring]
    refine (w289024 2 w512847).trans ?_
    rw [show (2 * (g * D t)) ^ 2 = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (w957357 _).trans (le_of_eq ?_)
    congr 1; ring

end Key

end w674163

namespace w674163

section w042895
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ0 w930011 q0 w087246 : F → F} {φ : F}
  (hc : ∀ g, v (w930011 g - δ0 g - φ * D g) ≤ v 2 * v g) (w085608 : w702175 v δ0 q0)
  (f1 : w702175 v w930011 w087246) (a0 : v090508 2 v δ0) {t : F} (ht : w476491 v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t)) (w378312 : D t ≠ 0)
include hc w085608 f1 a0 ht hB w378312

theorem w474098 {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v (v489398 D w930011 w087246 g h - v489398 D δ0 q0 g h) ≤ v 2 * size D v δ0 g h ^ 2 := by
  have w415429 := v233583 (w456816 D δ0 w930011 q0 w087246 φ) (w679687 hc w085608 f1 a0) (w668482 hc w085608 f1 a0)
    (w437745 hc w085608 f1) ht hB
  have w094685 : ∀ z, w087246 z = q0 z + w456816 D δ0 w930011 q0 w087246 φ z + r D δ0 w930011 φ z ^ 2 := fun z => by
    unfold w456816; ring
  have w110546 : ∀ z, w930011 z = δ0 z + φ * D z + 2 * r D δ0 w930011 φ z := w189959 D δ0 w930011 φ
  have w294159 := w437745 hc w085608 f1
  have hR := v250108 hc
  generalize w456816 D δ0 w930011 q0 w087246 φ = T at w415429 w094685 w294159
  generalize r D δ0 w930011 φ = R at w094685 w110546 hR
  have hκ : ∀ z, v (T z - D z ^ 2 * (T t / D t ^ 2)) ≤ v (2 * z ^ 2) := by
    intro z
    have hpos : 0 < v (D t ^ 2) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 w378312))
    have e : D t ^ 2 * (T z - D z ^ 2 * (T t / D t ^ 2)) = D t ^ 2 * T z - D z ^ 2 * T t := by
      field_simp
    have k := w415429 z
    rw [← e, show 2 * z ^ 2 * D t ^ 2 = D t ^ 2 * (2 * z ^ 2) by ring, map_mul, map_mul] at k
    exact (mul_le_mul_iff_right₀ hpos).mp k
  have hj : v (w403562 D δ0 g h) ≤ size D v δ0 g h := le_max_left _ _
  have w730512 : v (v407895 D g) ≤ size D v δ0 g h := (le_max_left _ _).trans (le_max_right _ _)
  have w638113 : v (v407895 D h) ≤ size D v δ0 g h := (le_max_right _ _).trans (le_max_right _ _)
  have hρ : ∀ z, z ≠ 0 → v (R z / z) ≤ 1 := fun z hz => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr hz))).mpr (hR z)
  have eq : v489398 D w930011 w087246 g h - v489398 D δ0 q0 g h =
      2 * (w403562 D δ0 g h * (R g / g * v407895 D h - R h / h * v407895 D g)) +
      2 * ((R g / g) ^ 2 * v407895 D h ^ 2 + (R h / h) ^ 2 * v407895 D g ^ 2 -
        (R g / g * (R h / h)) * (v407895 D g * v407895 D h)) +
      2 * ((T t / D t ^ 2 * v407895 D h ^ 2) * v407895 D g ^ 2) +
      (T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * v407895 D h ^ 2 +
      (T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * v407895 D g ^ 2 := by
    simp only [v489398, w403562, symbol, v407895]
    rw [w110546 g, w110546 h, w094685 g, w094685 h]
    ring
  rw [eq]
  have hL : v (R g / g * v407895 D h - R h / h * v407895 D g) ≤ size D v δ0 g h :=
    v.map_sub_le (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ g hg)).trans w638113)
      (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ h hh)).trans w730512)
  have T1 := w375114 _ hj hL
  have w074002 : v (2 * ((R g / g) ^ 2 * v407895 D h ^ 2 + (R h / h) ^ 2 * v407895 D g ^ 2 -
      (R g / g * (R h / h)) * (v407895 D g * v407895 D h))) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul]
    refine mul_le_mul' le_rfl (v.map_sub_le (v.map_add_le ?_ ?_) ?_)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ g hg) 2)).trans (pow_le_pow_left' w638113 2)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ h hh) 2)).trans (pow_le_pow_left' w730512 2)
    · rw [map_mul, map_mul, map_mul]
      refine (mul_le_of_le_one_left' (mul_le_one' (hρ g hg) (hρ h hh))).trans ?_
      rw [sq]; exact mul_le_mul' w730512 w638113
  have hC : v (T t / D t ^ 2 * v407895 D h ^ 2) ≤ 1 := by
    rw [v407895, div_pow, div_mul_div_comm, Valuation.map_div]
    refine (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr
      (mul_ne_zero (pow_ne_zero 2 w378312) (pow_ne_zero 2 hh))))).mpr ?_
    calc v (T t * D h ^ 2) ≤ v (t ^ 2 * D h ^ 2) :=
          w534775 ((w294159 t).trans_eq (map_pow v t 2).symm) le_rfl
      _ = v ((D h * t) ^ 2) := by rw [show t ^ 2 * D h ^ 2 = (D h * t) ^ 2 by ring]
      _ ≤ v ((h * D t) ^ 2) := w289024 2 ((hB h).trans_eq (map_mul v h (D t)).symm)
      _ = v (D t ^ 2 * h ^ 2) := by rw [show (h * D t) ^ 2 = D t ^ 2 * h ^ 2 by ring]
  have w561525 : v (2 * ((T t / D t ^ 2 * v407895 D h ^ 2) * v407895 D g ^ 2)) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_mul]
    refine mul_le_mul' le_rfl ((mul_le_of_le_one_left' hC).trans ?_)
    rw [map_pow]; exact pow_le_pow_left' w730512 2
  have hk : ∀ z, z ≠ 0 → v ((T z - D z ^ 2 * (T t / D t ^ 2)) / z ^ 2) ≤ v 2 := fun z hz => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 hz)))]
    exact (hκ z).trans_eq (map_mul v 2 (z ^ 2))
  have w276988 : v ((T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * v407895 D h ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk g hg) (pow_le_pow_left' w638113 2)
  have T5 : v ((T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * v407895 D g ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk h hh) (pow_le_pow_left' w730512 2)
  exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le T1 w074002) w561525) w276988) T5

end w042895

end w674163

theorem w674163 : w648018 := by
  intro K F _ _ _ _ _ D u hu S q0 q hb w029106 hf d g h hg hh
  obtain ⟨t, ht⟩ := hb
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have w378312 : D t ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hu.w727026
    have h1 := ht.2 (u i / u j)
    rw [h0, map_zero, mul_zero] at h1
    have h2 : D (u i / u j) * t = 0 := (S.w579066).zero_iff.mp (le_antisymm h1 zero_le)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hij h3
    · exact ht.1.1 h3
  exact w439130.w559789.w674163.w474098 hφ w029106 (w439130.w559789.w674163.w736199 S d (hf d)) S.w121116
    ht.1 ht.2 w378312 hg hh

end w439130.w559789
