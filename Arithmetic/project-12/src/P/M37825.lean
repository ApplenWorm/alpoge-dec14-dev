import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w265259

def w825404 {F : Type} [Field F] (δ w387423 : F → F) (g h : F) : F :=
  (δ g * w387423 h - δ h * w387423 g) / (g * h) / 2

def w357546 {F : Type} [Field F] (δ q w387423 : F → F) (g h : F) : F :=
  w825404 δ w387423 g h ^ 2 + q g / g ^ 2 * (w387423 h / h) ^ 2 + q h / h ^ 2 * (w387423 g / g) ^ 2 +
    w387423 g / g * (w387423 h / h)

lemma w326862 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : v489398 D δ q g h = w357546 δ q D g h := rfl

lemma w638516 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : w403562 D δ g h = w825404 δ D g h := rfl

lemma v867707 {F : Type} [Field F] (δ q w387423 : F → F) (x0 x1 z : F) (h2 : (2 : F) ≠ 0)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (hz : z ≠ 0) (hs : x0 + x1 + z = 1)
    (hD : w387423 z = -(w387423 x0 + w387423 x1)) (w866059 : w387423 (-1) = 0) (hq : q (x0 + x1 + z + -1) = 0)
    (hδ : δ (x0 + x1 + z + -1) = 0) :
    x0 ^ 2 * w357546 δ q w387423 x0 z + x1 ^ 2 * w357546 δ q w387423 x1 z -
        x0 * x1 * (w387423 z / z) * ((w387423 x0 / x0 - w387423 x1 / x1) + w387423 z / z) =
      -((w387423 z / z) ^ 2 * (q (x0 + x1) - q x0 - q x1 - x0 * x1 -
          ((δ (x0 + x1) - δ x0 - δ x1) / 2) ^ 2))
      - (w387423 z / z) ^ 2 * (q (x0 + x1 + z) - q (x0 + x1) - q z - (x0 + x1) * z -
          ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2) ^ 2)
      - (w387423 z / z) ^ 2 * (q (x0 + x1 + z + -1) - q (x0 + x1 + z) - q (-1) -
          (x0 + x1 + z) * -1 - ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2) ^ 2)
      - (w357546 δ q w387423 (-1) z - (w387423 z / z) ^ 2)
      - 2 * (x0 * w825404 δ w387423 x0 z * (x1 * w825404 δ w387423 x1 z) + x0 * w825404 δ w387423 x0 z * (-1 * w825404 δ w387423 (-1) z)
          + x1 * w825404 δ w387423 x1 z * (-1 * w825404 δ w387423 (-1) z)
          - (w387423 z / z) ^ 2 * ((δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2)
            + (δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2)
            + (δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2))
          + q z / z ^ 2 * w387423 x0 * w387423 x1 + (w387423 z / z) ^ 2 * (x0 * x1 + z * (x0 + x1))
          + w387423 z / z * x1 * w387423 x0) := by
  rw [hq, hδ]
  simp only [w357546, w825404, hD, w866059]
  obtain rfl : x1 = 1 - x0 - z := by linear_combination hs
  field_simp
  ring

lemma w279000 {F : Type} [Field F] (δ w387423 : F → F) (a b c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hD : w387423 c = -(w387423 a + w387423 b)) :
    b * w825404 δ w387423 b c + a * w825404 δ w387423 a c = w387423 c / c * ((δ a + δ b + δ c) / 2) := by
  simp only [w825404]
  rw [hD]
  field_simp
  ring

lemma conv {F : Type} [Field F] (δ w387423 : F → F) (U a c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (w838079 : w387423 (-a) = -w387423 a) (w058356 : w387423 (-c) = -w387423 c) :
    U * (-a * w825404 δ w387423 (-a) (-c)) = -(U * a * w825404 δ w387423 a c
      - (δ (-a) + δ a) / 2 * (U * (w387423 c / c)) + (δ (-c) + δ c) / 2 / c * (U * a * (w387423 a / a))) := by
  simp only [w825404, w838079, w058356]
  field_simp
  ring

lemma w351873 {F : Type} [Field F] (δ w387423 : F → F) (U c : F) (h2 : (2 : F) ≠ 0)
    (hc : c ≠ 0) (w866059 : w387423 (-1) = 0) (w058356 : w387423 (-c) = -w387423 c) :
    U * (-1 * w825404 δ w387423 (-1) (-c)) = δ (-1) / 2 * (U * (w387423 c / c)) := by
  simp only [w825404, w866059, w058356]
  field_simp
  ring


section
variable {F : Type} [Field F] (w : Valuation F Γ)

lemma w178411 {X Y : F} {r : Γ} (hY : Y ≠ 0) (h : w X ≤ w Y * r) : w (X / Y) ≤ r := by
  have hw : w Y ≠ 0 := (Valuation.ne_zero_iff w).mpr hY
  rw [map_div₀]
  calc w X / w Y = w X * (w Y)⁻¹ := div_eq_mul_inv _ _
    _ ≤ w Y * r * (w Y)⁻¹ := mul_le_mul_left h _
    _ = r := by rw [mul_comm (w Y) r, mul_assoc, mul_inv_cancel₀ hw, mul_one]

lemma w632640 {A B : F} {R : Γ} (hA : w A ≤ 1) (hB : w B ≤ R) : w (A * B) ≤ R := by
  rw [map_mul]
  calc w A * w B ≤ 1 * R := mul_le_mul' hA hB
    _ = R := one_mul R

lemma v042171 {P Q C : F} {R : Γ} (hP : w P ≤ R) (hQ : w Q ≤ R) (hC : w C ≤ 1) :
    w (P * Q * C) ≤ R ^ 2 := by
  rw [map_mul, map_mul, sq]
  calc w P * w Q * w C ≤ R * R * 1 := mul_le_mul' (mul_le_mul' hP hQ) hC
    _ = R * R := mul_one _

lemma v760076 (U ω A1 A2 w800264 E2 w253539 w223984 w501625 e1 e2 w694113 w196408 d0 d1 x0 x1 z : F) (R : Γ)
    (hω : w (U * ω) ≤ R) (hy0 : w (U * w253539) ≤ R) (hy1 : w (U * w223984) ≤ R) (w722886 : w (U * w501625) ≤ R)
    (w579870 : w (U * d0) ≤ R) (w110546 : w (U * d1) ≤ R) (he1 : w e1 ≤ 1) (w441559 : w e2 ≤ 1)
    (w166399 : w w694113 ≤ 1) (hQ : w w196408 ≤ 1) (hx0 : w x0 ≤ 1) (hx1 : w x1 ≤ 1) (hz : w z ≤ 1)
    (hA1 : w A1 ≤ w 2) (hA2 : w A2 ≤ w 2) (w427030 : w w800264 ≤ w 2) (hE : w E2 ≤ w 2 * w ω ^ 2) :
    w (U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * w800264 - E2 -
      2 * (w253539 * w223984 + w253539 * w501625 + w223984 * w501625 - ω ^ 2 * (e1 * e2 + e1 * w694113 + e2 * w694113) + w196408 * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0))) ≤ w 2 * R ^ 2 := by
  have key : U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * w800264 - E2 -
      2 * (w253539 * w223984 + w253539 * w501625 + w223984 * w501625 - ω ^ 2 * (e1 * e2 + e1 * w694113 + e2 * w694113) + w196408 * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0)) =
      -((U * ω) ^ 2 * A1) - (U * ω) ^ 2 * A2 - (U * ω) ^ 2 * w800264 - U ^ 2 * E2 -
      2 * ((U * w253539) * (U * w223984) * 1 + (U * w253539) * (U * w501625) * 1 + (U * w223984) * (U * w501625) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * w694113 + e2 * w694113) + (U * d0) * (U * d1) * w196408
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) := by ring
  rw [key]
  have hA : ∀ A : F, w A ≤ w 2 → w ((U * ω) ^ 2 * A) ≤ w 2 * R ^ 2 := fun A h => by
    rw [map_mul, map_pow]
    calc w (U * ω) ^ 2 * w A ≤ R ^ 2 * w 2 := mul_le_mul' (pow_le_pow_left' hω 2) h
      _ = w 2 * R ^ 2 := mul_comm _ _
  have w745764 : w (U ^ 2 * E2) ≤ w 2 * R ^ 2 := by
    rw [map_mul, map_pow]
    calc w U ^ 2 * w E2 ≤ w U ^ 2 * (w 2 * w ω ^ 2) := mul_le_mul_right hE _
      _ = w 2 * w (U * ω) ^ 2 := by rw [map_mul, mul_pow]; ac_rfl
      _ ≤ w 2 * R ^ 2 := mul_le_mul_right (pow_le_pow_left' hω 2) _
  have h1 : w (1 : F) ≤ 1 := by rw [map_one]
  have hee : w (e1 * e2 + e1 * w694113 + e2 * w694113) ≤ 1 :=
    w.map_add_le (w.map_add_le (w632640 w he1 w441559) (w632640 w he1 w166399)) (w632640 w w441559 w166399)
  have hxx : w (x0 * x1 + z * (x0 + x1)) ≤ 1 :=
    w.map_add_le (w632640 w hx0 hx1) (w632640 w hz (w.map_add_le hx0 hx1))
  have hS : w ((U * w253539) * (U * w223984) * 1 + (U * w253539) * (U * w501625) * 1 + (U * w223984) * (U * w501625) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * w694113 + e2 * w694113) + (U * d0) * (U * d1) * w196408
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) ≤ R ^ 2 :=
    w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le
      (v042171 w hy0 hy1 h1) (v042171 w hy0 w722886 h1)) (v042171 w hy1 w722886 h1)) (v042171 w hω hω hee))
      (v042171 w w579870 w110546 hQ)) (v042171 w hω hω hxx)) (v042171 w hω w579870 hx1)
  have w109726 : w (2 * ((U * w253539) * (U * w223984) * 1 + (U * w253539) * (U * w501625) * 1 + (U * w223984) * (U * w501625) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * w694113 + e2 * w694113) + (U * d0) * (U * d1) * w196408
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1)) ≤
      w 2 * R ^ 2 := by
    rw [map_mul]; exact mul_le_mul_right hS _
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le
    (by rw [Valuation.map_neg]; exact hA A1 hA1) (hA A2 hA2)) (hA w800264 w427030)) w745764) w109726

end

end w265259

theorem w265259 : w052174 := by
  intro hL K F _ _ _ _ _ D u hs w δ q w503105 hA hF hmax
  have hL2 : ∀ h : F, h ≠ 0 → w (v489398 D δ q (-1) h - v407895 D h ^ 2) ≤ w 2 * w (v407895 D h) ^ 2 :=
    fun h hh => (hL K F D u hs w δ q w503105 hA hF 1 h 1 one_ne_zero hh one_ne_zero).2.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hU : u 3 ≠ 0 := hs.ne 3
  have hle : ∀ i, w (u i) ≤ w (u 3) := fun i => by
    rw [hmax]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hs.eq
  have w389016 : ∀ g h : F, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hA.add g h; rwa [Nat.cast_ofNat] at this
  have w395965 : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hA.mul g h; rwa [Nat.cast_ofNat] at this
  have w522544 : δ 0 = 0 := by
    have h := w395965 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h := w395965 1 1
    simp only [map_one, mul_one, one_mul] at h
    have h' : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [h', Valuation.map_neg] at h
  have w728815 : w (δ (-1)) ≤ w 2 := by
    have h := w389016 1 (-1)
    rw [add_neg_cancel, w522544, Valuation.map_neg, map_one, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]; exact w.map_sub_le (by rw [Valuation.map_neg]; exact h) hδ1
  have w190203 : q 0 = 0 := by
    have h := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hμ : ∀ g, w (δ (-g) + δ g) ≤ w 2 * w g := fun g => by
    have h := w395965 (-1) g
    rw [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]; refine w.map_add_le h ?_
    rw [map_mul]
    calc w g * w (δ (-1)) ≤ w g * w 2 := mul_le_mul_right w728815 _
      _ = w 2 * w g := mul_comm _ _
  have w704588 : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w (δ (g + h) - δ g - δ h) ≤ w 2 := fun g h hg hh =>
    calc _ ≤ w 2 * max (w g) (w h) := w389016 g h
      _ ≤ w 2 * 1 := mul_le_mul_right (max_le hg hh) _
      _ = w 2 := mul_one _
  have he : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w ((δ (g + h) - δ g - δ h) / 2) ≤ 1 :=
    fun g h hg hh => w265259.w178411 w h2 (by rw [mul_one]; exact w704588 g h hg hh)
  have hFa : ∀ g h : F, w g ≤ 1 → w h ≤ 1 →
      w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w 2 :=
    fun g h hg hh => calc _ ≤ w 2 * max (w g) (w h) ^ 2 := hF.add g h
      _ ≤ w 2 * 1 := mul_le_mul_right (pow_le_one' (max_le hg hh) 2) _
      _ = w 2 := mul_one _
  have w866059 : D (-1 : F) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have w547519 : ∀ g : F, D (-g) = -D g := fun g => map_neg D g
  have w382363 : v674267 D δ q u = v489398 D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by simp only [v674267, neg_div]
  have s2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have w624511 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have w136683 : v674267 D δ q (u ∘ swap 0 1) = v489398 D δ q (-(u 0 / u 3)) (-(u 2 / u 3)) := by
    simp only [v674267, Function.comp_apply, swap_apply_right, s2, w624511, neg_div]
  have w550909 : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
  rw [w382363, w136683, show w868153 D u = v407895 D (u 0 / u 1) + v407895 D (u 2 / u 3) from rfl, w550909]
  have hu0 : u 0 = u 3 * (u 0 / u 3) := by field_simp
  have hu1 : u 1 = u 3 * (u 1 / u 3) := by field_simp
  have hu2 : u 2 = u 3 * (u 2 / u 3) := by field_simp
  have hwa : w (u 0 / u 3) ≤ 1 := w265259.w178411 w hU (by rw [mul_one]; exact hle 0)
  have hwb : w (u 1 / u 3) ≤ 1 := w265259.w178411 w hU (by rw [mul_one]; exact hle 1)
  have hwc : w (u 2 / u 3) ≤ 1 := w265259.w178411 w hU (by rw [mul_one]; exact hle 2)
  have ha : u 0 / u 3 ≠ 0 := div_ne_zero (hs.ne 0) hU
  have hb : u 1 / u 3 ≠ 0 := div_ne_zero (hs.ne 1) hU
  have hc : u 2 / u 3 ≠ 0 := div_ne_zero (hs.ne 2) hU
  generalize u 0 / u 3 = a at hu0 hwa ha ⊢
  generalize u 1 / u 3 = b at hu1 hwb hb ⊢
  generalize u 2 / u 3 = c at hu2 hwc hc ⊢
  have habc : a + b + c = -1 := by
    rw [hu0, hu1, hu2] at hsum
    have h' : u 3 * (a + b + c + 1) = 0 := by linear_combination hsum
    have := (mul_eq_zero.mp h').resolve_left hU
    linear_combination this
  rw [hu0, hu1]
  have w088767 : D c = -(D a + D b) := by
    have h := congrArg D habc
    rw [map_add, map_add, w866059] at h
    linear_combination h
  have hwn : ∀ g : F, w g ≤ 1 → w (-g) ≤ 1 := fun g hg => by rwa [Valuation.map_neg]
  have hw1 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  have w533920 : w (u 3 * a * w265259.w825404 δ D a c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * v407895 D c)) := by
    calc w (u 3 * a * w265259.w825404 δ D a c) = w (u 3 * a) * w (w403562 D δ a c) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have hRb : w (u 3 * b * w265259.w825404 δ D b c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * v407895 D c)) := by
    calc w (u 3 * b * w265259.w825404 δ D b c) = w (u 3 * b) * w (w403562 D δ b c) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have w025507 : w (u 3 * a * (D a / a)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * v407895 D c)) := by
    calc w (u 3 * a * (D a / a)) = w (u 3 * a) * w (v407895 D a) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have w923269 : w (u 3 * b * (D b / b)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * v407895 D c)) := by
    calc w (u 3 * b * (D b / b)) = w (u 3 * b) * w (v407895 D b) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have w974540 : w (u 3 * (D c / c)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * v407895 D c)) := le_max_right _ _
  have w989617 : ∀ g, w g ≤ 1 → w ((δ (-g) + δ g) / 2) ≤ 1 := fun g hg =>
    w265259.w178411 w h2 (le_trans (hμ g)
      (by rw [mul_one]; exact mul_le_mul_right hg _ |>.trans (le_of_eq (mul_one _))))
  have w611074 : ∀ g, g ≠ 0 → w ((δ (-g) + δ g) / 2 / g) ≤ 1 := fun g hg =>
    w265259.w178411 w hg (by rw [mul_one]; exact w265259.w178411 w h2 (hμ g))
  refine ⟨?_, ?_⟩
  ·
    have w456038 : u 3 * b * w403562 D δ b c + u 3 * a * w403562 D δ a c =
        u 3 * v407895 D c * ((δ a + δ b + δ c) / 2) := by
      rw [w265259.w638516, w265259.w638516, mul_assoc, mul_assoc, ← mul_add,
        w265259.w279000 δ D a b c h2 ha hb hc w088767]
      simp only [v407895]; ring
    have e : δ a + δ b + δ c = -(δ (a + b) - δ a - δ b) - (δ (a + b + c) - δ (a + b) - δ c) +
        δ (-1) := by rw [← habc]; ring
    have hS : w ((δ a + δ b + δ c) / 2) ≤ 1 := by
      refine w265259.w178411 w h2 ?_
      rw [mul_one, e]
      refine w.map_add_le (w.map_sub_le ?_ (w704588 _ _ (w.map_add_le hwa hwb) hwc)) w728815
      rw [Valuation.map_neg]; exact w704588 _ _ hwa hwb
    rw [w456038, map_mul]
    calc w (u 3 * v407895 D c) * w ((δ a + δ b + δ c) / 2) ≤ w (u 3 * v407895 D c) * 1 :=
        mul_le_mul_right hS _
      _ = w (u 3 * v407895 D c) := mul_one _
  ·
    have w390042 : v407895 D (a / b) = D a / a - D b / b := by
      simp only [v407895]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
    have w180622 : (u 3 * b) ^ 2 * v489398 D δ q (-b) (-c) + (u 3 * a) ^ 2 * v489398 D δ q (-a) (-c) -
        u 3 * a * (u 3 * b) * v407895 D c * (v407895 D (a / b) + v407895 D c) =
        u 3 ^ 2 * ((-a) ^ 2 * w265259.w357546 δ q D (-a) (-c) +
          (-b) ^ 2 * w265259.w357546 δ q D (-b) (-c) -
          -a * -b * (D (-c) / -c) * ((D (-a) / -a - D (-b) / -b) + D (-c) / -c)) := by
      rw [w265259.w326862, w265259.w326862, w390042]; simp only [v407895, w547519, neg_div_neg_eq]; ring
    have hs' : -a + -b + -c = 1 := by linear_combination -habc
    have w333658 : -a + -b + -c + -1 = 0 := by linear_combination -habc
    rw [w180622, w265259.v867707 δ q D (-a) (-b) (-c) h2 (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
      (neg_ne_zero.mpr hc) hs' (by rw [w547519, w547519, w547519, w088767]; ring) w866059 (by rw [w333658, w190203])
      (by rw [w333658, w522544])]
    have hωc : D (-c) / -c = D c / c := by rw [w547519, neg_div_neg_eq]
    refine w265259.v760076 w (u 3) (D (-c) / -c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [hωc]; exact w974540) ?_ ?_ ?_ ?_ ?_ (he _ _ (hwn a hwa) (hwn b hwb))
      (he _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (he _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1) ?_
      (hwn a hwa) (hwn b hwb) (hwn c hwc) (hFa _ _ (hwn a hwa) (hwn b hwb))
      (hFa _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (hFa _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1)
      (hL2 (-c) (neg_ne_zero.mpr hc))
    · rw [w265259.conv δ D (u 3) a c h2 ha hc (w547519 a) (w547519 c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le w533920 (w265259.w632640 w (w989617 a hwa) w974540))
        (w265259.w632640 w (w611074 c hc) w025507)
    · rw [w265259.conv δ D (u 3) b c h2 hb hc (w547519 b) (w547519 c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le hRb (w265259.w632640 w (w989617 b hwb) w974540))
        (w265259.w632640 w (w611074 c hc) w923269)
    · rw [w265259.w351873 δ D (u 3) c h2 hc w866059 (w547519 c)]
      exact w265259.w632640 w (w265259.w178411 w h2 (by rw [mul_one]; exact w728815)) w974540
    · have e : u 3 * D (-a) = -(u 3 * a * (D a / a)) := by rw [w547519]; field_simp
      rw [e, Valuation.map_neg]; exact w025507
    · have e : u 3 * D (-b) = -(u 3 * b * (D b / b)) := by rw [w547519]; field_simp
      rw [e, Valuation.map_neg]; exact w923269
    · exact w265259.w178411 w (pow_ne_zero 2 (neg_ne_zero.mpr hc))
        (by rw [mul_one, map_pow]; exact hF.bound (-c))

end w439130.w559789
