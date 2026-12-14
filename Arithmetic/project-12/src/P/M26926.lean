import P.M91299

noncomputable section
namespace w439130.w165290
open Classical w439130.w469703 w439130.w057554 w439130.w559789

variable {K F : Type} [Field K] [Field F] [Algebra K F] (E : Derivation K F F) (u θ η : Fin 4 → F) (δ : F → F)
def w215611 (i j : Fin 4) : F := v407895 E (u i) - v407895 E (u j)
def w603763 (i j : Fin 4) : F := w215611 E u i j - (θ i - θ j)
def v387176 (i : Fin 4) : F := -u i / u 3
def v413562 : F := w215611 E u 0 3 - w215611 E u 1 3 + w215611 E u 2 3
def w059037 (x y : F) : F := x * E y - y * E x
def w398810 (i j : Fin 4) : F := η i - η j + δ (w603763 E u θ i j)
def w902096 : F := w059037 E (w215611 E u 1 3) (w215611 E u 2 3)
def w829584 : F := δ (v413562 E u) * w902096 E u - w398810 E u θ η δ 1 3 * w059037 E (v413562 E u) (w215611 E u 2 3) +
  w398810 E u θ η δ 2 3 * w059037 E (v413562 E u) (w215611 E u 1 3)
def w866551 : F := w215611 E u 1 3 * w398810 E u θ η δ 2 3 - w215611 E u 2 3 * w398810 E u θ η δ 1 3
def w617383 (i : Fin 4) : F := δ (v387176 u i) / v387176 u i - w866551 E u θ η δ / w902096 E u * w215611 E u i 3
def w459300 : F := w829584 E u θ η δ + w902096 E u * v413562 E u * w617383 E u θ η δ 0 / 7
def w153466 : F := δ (v387176 u 0) / v387176 u 0 * w215611 E u 1 3 - δ (v387176 u 1) / v387176 u 1 * w215611 E u 0 3
def w101007 : F := w059037 E (w215611 E u 1 3) (w215611 E u 0 3) + w215611 E u 0 3 * w215611 E u 1 3 * (w215611 E u 0 3 - w215611 E u 1 3)
def w065886 : F := w101007 E u - 6 / 7 * w215611 E u 1 3 * w603763 E u θ 0 3 ^ 2
def w174216 : F := v387176 u 0 * v387176 u 1 / v387176 u 2 ^ 3
def v324100 {α : Type} (m : Fin 4) (x : Fin 4 → α) : Fin 4 → α :=
  ![x, ![x 1, x 0, x 3, x 2], ![x 2, x 3, x 0, x 1], ![x 3, x 2, x 1, x 0]] m
structure w063846 : Prop where
  sum : u 0 + u 1 + u 2 + u 3 = 0
  ne : ∀ i, u i ≠ 0
  w456816 : θ 0 + θ 2 = θ 1 + θ 3
  w368920 : η 0 + η 2 = η 1 + η 3
  w220534 : ∀ i, E (θ i) = 0
variable {E u θ η δ} {w : Valuation F Γ}
theorem v715385 {P : Fin 4 → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) (i : Fin 4) : P i := by
  fin_cases i
  exacts [a, b, c, d]
theorem w267851 {α : Type} {P : α → Prop} {x : Fin 4 → α} (h : ∀ i, P (x i)) : ∀ m i, P (v324100 m x i) :=
  v715385 h (v715385 (h 1) (h 0) (h 3) (h 2)) (v715385 (h 2) (h 3) (h 0) (h 1)) (v715385 (h 3) (h 2) (h 1) (h 0))
theorem w875444 {α : Type} (x : Fin 4 → α) (m i : Fin 4) : v324100 m x i = x (v324100 m id i) := by
  fin_cases m <;> fin_cases i <;> rfl
theorem w950455 : ∀ m i j : Fin 4, i ≠ j → v324100 m id i ≠ v324100 m id j := by decide
theorem w262950 : ∀ m : Fin 4, v324100 m id 0 = m := by decide
namespace w063846
variable (h : w063846 E u θ η)
include h
theorem v324100 (m : Fin 4) : w063846 E (v324100 m u) (v324100 m θ) (v324100 m η) := by
  refine ⟨?_, w267851 (P := (· ≠ 0)) h.ne m, ?_, ?_, w267851 (P := fun x => E x = 0) h.w220534 m⟩ <;> fin_cases m <;>
    simp [w165290.v324100] <;>
    first | linear_combination h.sum | linear_combination h.w456816 | linear_combination -h.w456816 | linear_combination h.w368920 | linear_combination -h.w368920
theorem w586492 (i : Fin 4) : v387176 u i ≠ 0 := div_ne_zero (neg_ne_zero.2 (h.ne i)) (h.ne 3)
theorem w330596 (i : Fin 4) : v407895 E (v387176 u i) = w215611 E u i 3 := by
  rw [v387176, w829665 (neg_ne_zero.2 (h.ne i)) (h.ne 3), map_neg, neg_div_neg_eq]; rfl
theorem w349106 (i : Fin 4) : E (v387176 u i) = v387176 u i * w215611 E u i 3 := by rw [← h.w330596, v407895, mul_div_cancel₀ _ (h.w586492 i)]
theorem w774165 (i : Fin 4) : E (u i) = u i * v407895 E (u i) := by rw [v407895, mul_div_cancel₀ _ (h.ne i)]
theorem w575353 : v387176 u 0 + v387176 u 1 + v387176 u 2 = 1 := by
  have := h.ne 3
  simp only [v387176]; field_simp; linear_combination -h.sum
theorem v385814 : v387176 u 0 * w215611 E u 0 3 + v387176 u 1 * w215611 E u 1 3 + v387176 u 2 * w215611 E u 2 3 = 0 := by
  simpa only [map_add, h.w349106, Derivation.map_one_eq_zero] using congrArg E h.w575353
theorem v073874 : v387176 u 0 * (E (w215611 E u 0 3) + w215611 E u 0 3 ^ 2) + v387176 u 1 * (E (w215611 E u 1 3) + w215611 E u 1 3 ^ 2) +
    v387176 u 2 * (E (w215611 E u 2 3) + w215611 E u 2 3 ^ 2) = 0 := by
  have := congrArg E h.v385814
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.w349106, map_zero] at this
  linear_combination this
theorem w639696 (i j : Fin 4) : E (w603763 E u θ i j) = E (w215611 E u i j) := by
  rw [w603763, map_sub, map_sub E (θ i), h.w220534, h.w220534, sub_zero, sub_zero]
theorem w061671 : w603763 E u θ 0 3 = v413562 E u + w603763 E u θ 1 3 - w603763 E u θ 2 3 := by
  simp only [w603763, v413562]; linear_combination -h.w456816
theorem w161139 (m : Fin 4) : w174216 (w165290.v324100 m u) * w101007 E (w165290.v324100 m u) ^ 4 = w174216 u * w101007 E u ^ 4 := by
  have a1 := congrArg E h.sum
  simp only [map_add, h.w774165, map_zero] at a1
  have a2 := congrArg E a1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, h.w774165, map_zero] at a2
  have key : ∀ i j : Fin 4, ∑ k, u k * ((v407895 E (u i) * (v407895 E (u j) ^ 2 + E (v407895 E (u j))) -
      v407895 E (u j) * (v407895 E (u i) ^ 2 + E (v407895 E (u i)))) + (v407895 E (u i) ^ 2 + E (v407895 E (u i)) -
      (v407895 E (u j) ^ 2 + E (v407895 E (u j)))) * v407895 E (u k) + (v407895 E (u j) - v407895 E (u i)) * (v407895 E (u k) ^ 2 + E (v407895 E (u k)))) = 0 :=
    fun i j => by
      rw [Fin.sum_univ_four]
      linear_combination (v407895 E (u i) * (v407895 E (u j) ^ 2 + E (v407895 E (u j))) -
        v407895 E (u j) * (v407895 E (u i) ^ 2 + E (v407895 E (u i)))) * h.sum + (v407895 E (u i) ^ 2 + E (v407895 E (u i)) -
        (v407895 E (u j) ^ 2 + E (v407895 E (u j)))) * a1 + (v407895 E (u j) - v407895 E (u i)) * a2
  simp only [Fin.sum_univ_four] at key
  have e : w101007 E (w165290.v324100 m u) = w165290.v324100 m u 2 * w101007 E u / u 2 := by
    rw [eq_div_iff (h.ne 2)]
    revert m
    refine v715385 ?_ ?_ ?_ ?_ <;> simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w101007, w059037, w215611, map_sub]
    · ring
    · linear_combination key 0 1
    · linear_combination key 1 3
    · linear_combination -key 0 3
  have := h.ne 0; have := h.ne 1; have := h.ne 2; have := h.ne 3
  refine (congrArg (fun z => w174216 (w165290.v324100 m u) * z ^ 4) e).trans ?_
  clear e
  revert m
  refine v715385 ?_ ?_ ?_ ?_ <;> simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w174216, v387176] <;> field_simp
end w063846

theorem w833574 (h : v090508 2 w δ) : δ 0 = 0 := by simpa using h.add 0 0
theorem w664444 (h : v090508 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x + y) = δ x + δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := w377413 (x := δ (x + y) - δ x - δ y) (y := 2 * z) ((h.add x y).trans (by
    rw [map_mul, Nat.cast_ofNat]; exact mul_le_mul' le_rfl (max_le a b)))
  exact ⟨r, hr, by linear_combination e⟩
theorem w208890 (h : v090508 2 w δ) {x y z : F} (a : w x ≤ w z) (b : w y ≤ w z) :
    ∃ r ∈ w.valuationSubring, δ (x - y) = δ x - δ y + 2 * z * r := by
  obtain ⟨r, hr, e⟩ := w664444 h (w.map_sub_le a b) b
  rw [sub_add_cancel] at e
  exact ⟨-r, neg_mem hr, by linear_combination -e⟩
theorem w648616 (h : v090508 2 w δ) {y z : F} (b : w y ≤ w z) : ∃ r ∈ w.valuationSubring, δ (-y) = -δ y + 2 * z * r := by
  simpa [w833574 h] using w208890 h (x := 0) (by simp) b
theorem w683508 (h : v090508 2 w δ) (x y : F) : ∃ r ∈ w.valuationSubring, δ (x * y) = x * δ y + y * δ x + 2 * (x * y) * r := by
  obtain ⟨r, hr, e⟩ := w377413 (x := δ (x * y) - x * δ y - y * δ x) (y := 2 * (x * y)) ((h.mul x y).trans_eq (by
    rw [map_mul, map_mul, Nat.cast_ofNat]))
  exact ⟨r, hr, by linear_combination e⟩
theorem w481035 (h2 : w 2 < 1) {x y : F} (a : w y = 1) (b : w (x - y) ≤ w 2) : w x = 1 :=
  (w.map_eq_of_sub_lt ((b.trans_lt h2).trans_eq a.symm)).trans a

variable (E u θ η w) in
structure w300491 (x : F) : Prop extends w063846 E u θ η where
  two : w 2 < 1
  w726451 : x ∈ w.valuationSubring
  w507285 : w (v387176 u 0) = w (x ^ 28)
  g1 : w (v387176 u 1) = 1
  g2 : w (v387176 u 2) = 1
  un : ∀ i j, i ≠ j → w (θ i - θ j) = 1
  p1 : w (w603763 E u θ 1 3) ≤ w 2
  p2 : w (w603763 E u θ 2 3) ≤ w 2
  w605533 : w (x ^ 4 * v413562 E u) ≤ w 2
namespace w300491
variable [CharZero F] {x : F} (h : w300491 E u θ η w x)
include h
omit [CharZero F] in
theorem w550863 : (7 : F)⁻¹ ∈ w.valuationSubring :=
  w786551 (w481035 h.two w.map_one (w741303 (r := 3) (ofNat_mem _ _) (by norm_num)))
omit [CharZero F] in
theorem v799560 : w (w215611 E u 1 3) = 1 := w481035 h.two (h.un 1 3 (by decide)) h.p1
omit [CharZero F] in
theorem w747348 : w (w215611 E u 2 3) = 1 := w481035 h.two (h.un 2 3 (by decide)) h.p2
omit [CharZero F] in
theorem v918797 : w (x ^ 4 * w603763 E u θ 0 3) ≤ w 2 := by
  rw [h.tow063846.w061671, mul_sub, mul_add]
  exact w.map_sub_le (w.map_add_le h.w605533 ((w741303 (pow_mem h.w726451 4) (mul_comm _ _)).trans h.p1))
    ((w741303 (pow_mem h.w726451 4) (mul_comm _ _)).trans h.p2)
variable (hz : w (x ^ 7 * w065886 E u θ) ≤ w 8)
include hz
theorem w229605 : w (w902096 E u - -(w215611 E u 1 3 * w215611 E u 2 3 * (w215611 E u 2 3 - w215611 E u 1 3))) ≤ w 2 := by
  obtain ⟨r, hr, e1⟩ := w377413 h.w507285.le
  obtain ⟨s, hs, e2⟩ := w377413 h.v918797
  obtain ⟨t, ht, w694113⟩ := w377413 hz
  have := h.w726451; have := h.w550863
  have w654381 : w215611 E u 1 3 ∈ w.valuationSubring := h.v799560.le
  · rw [← one_mul (w _), ← h.g2, ← map_mul]
    refine w741303 (r := -(r * (4 * x ^ 21 * t + 12 * 7⁻¹ * w215611 E u 1 3 * x ^ 20 * s ^ 2))) (by vr) ?_
    simp only [w065886, w101007, w902096, w059037] at w694113 ⊢
    linear_combination w215611 E u 1 3 * h.tow063846.v073874 - (E (w215611 E u 1 3) + w215611 E u 1 3 ^ 2) * h.tow063846.v385814 -
      (w215611 E u 1 3 * E (w215611 E u 0 3) - w215611 E u 0 3 * E (w215611 E u 1 3) + w215611 E u 0 3 * w215611 E u 1 3 * (w215611 E u 0 3 - w215611 E u 1 3)) * e1 -
      r * x ^ 21 * w694113 - r * x ^ 20 * (6 / 7 * w215611 E u 1 3) * (x ^ 4 * w603763 E u θ 0 3 + 2 * s) * e2
theorem w064955 : w (w902096 E u) = 1 := w481035 h.two (by
  rw [Valuation.map_neg, map_mul, map_mul, h.v799560, h.w747348, w481035 h.two (h.un 2 1 (by decide))
    ((congrArg w (by simp only [w603763]; ring)).trans_le (w.map_sub_le h.p2 h.p1)), one_mul, one_mul]) (h.w229605 hz)
theorem w047994 : x ^ 7 * (w059037 E (v413562 E u) (w215611 E u 1 3) - w215611 E u 1 3 * v413562 E u * w215611 E u 0 3 / 7) ∈ w.valuationSubring ∧
    x ^ 7 * (w059037 E (v413562 E u) (w215611 E u 2 3) - w215611 E u 2 3 * v413562 E u * w215611 E u 0 3 / 7) ∈ w.valuationSubring := by
  have := h.w726451; have := h.w550863; have := w786551 h.v799560
  have w654381 : w215611 E u 1 3 ∈ w.valuationSubring := h.v799560.le
  have w635820 : w215611 E u 2 3 ∈ w.valuationSubring := h.w747348.le
  have w078915 : w902096 E u ∈ w.valuationSubring := (h.w064955 hz).le
  have w676561 : x ^ 7 * w065886 E u θ ∈ w.valuationSubring := hz.trans (show (8 : F) ∈ w.valuationSubring by vr)
  have w443908 : x ^ 4 * v413562 E u ∈ w.valuationSubring := h.w605533.trans h.two.le
  have w269608 : θ 0 - θ 3 ∈ w.valuationSubring := (h.un 0 3 (by decide)).le
  have a0 : w215611 E u 1 3 ≠ 0 := fun z => by simpa [z] using h.v799560
  have c1 : x ^ 7 * (w059037 E (v413562 E u) (w215611 E u 1 3) - w215611 E u 1 3 * v413562 E u * w215611 E u 0 3 / 7) ∈ w.valuationSubring := by
    rw [show x ^ 7 * (w059037 E (v413562 E u) (w215611 E u 1 3) - w215611 E u 1 3 * v413562 E u * w215611 E u 0 3 / 7) = -(x ^ 7 * w065886 E u θ) -
      x ^ 7 * w902096 E u - w215611 E u 1 3 * 7⁻¹ * x ^ 3 * ((6 * w215611 E u 1 3 + w215611 E u 2 3 - 12 * (θ 0 - θ 3)) *
        (x ^ 4 * v413562 E u + x ^ 4 * (w215611 E u 1 3 - w215611 E u 2 3)) + 6 * x ^ 4 * (θ 0 - θ 3) ^ 2) by
      simp only [w065886, w101007, w902096, w059037, v413562, w603763, map_add, map_sub]; ring]
    vr
  refine ⟨c1, ?_⟩
  rw [show x ^ 7 * (w059037 E (v413562 E u) (w215611 E u 2 3) - w215611 E u 2 3 * v413562 E u * w215611 E u 0 3 / 7) = (w215611 E u 1 3)⁻¹ *
    (w215611 E u 2 3 * (x ^ 7 * (w059037 E (v413562 E u) (w215611 E u 1 3) - w215611 E u 1 3 * v413562 E u * w215611 E u 0 3 / 7)) +
      x ^ 3 * (x ^ 4 * v413562 E u) * w902096 E u) by simp only [w902096, w059037]; field_simp; ring]
  vr
theorem shift {δ' : F → F} {φ : F} (hc : ∀ g, w (δ' g - δ g - φ * E g) ≤ w 2 * w g) :
    w (w617383 E u θ η δ' 1 - w617383 E u θ η δ 1) ≤ w 2 ∧ w (x ^ 7 * (w459300 E u θ η δ' - w459300 E u θ η δ)) ≤ w 4 ∧
      (x = 1 → w (w829584 E u θ η δ' - w829584 E u θ η δ) ≤ w 4) ∧ w (w153466 E u δ' - w153466 E u δ) ≤ w 2 * max 1 (w (w215611 E u 0 3)) := by
  have f : ∀ g, ∃ r ∈ w.valuationSubring, δ' g = δ g + φ * E g + 2 * g * r := fun g => by
    obtain ⟨r, hr, e⟩ := w377413 ((hc g).trans_eq (map_mul w _ _).symm)
    exact ⟨r, hr, by linear_combination e⟩
  obtain ⟨w575353, _, e0⟩ := f (v413562 E u)
  obtain ⟨r1, _, e1⟩ := f (w603763 E u θ 1 3)
  obtain ⟨r2, _, e2⟩ := f (w603763 E u θ 2 3)
  obtain ⟨w080042, _, w694113⟩ := f (v387176 u 0)
  obtain ⟨w773159, _, w033666⟩ := f (v387176 u 1)
  obtain ⟨s1, _, f1⟩ := w377413 h.p1
  obtain ⟨s2, _, f2⟩ := w377413 h.p2
  obtain ⟨s0, _, w085608⟩ := w377413 h.w605533
  obtain ⟨n1, w570428⟩ := h.w047994 hz
  have := h.w726451; have := h.w550863; have := w786551 (h.w064955 hz)
  have w654381 : w215611 E u 1 3 ∈ w.valuationSubring := h.v799560.le
  have w635820 : w215611 E u 2 3 ∈ w.valuationSubring := h.w747348.le
  have w078915 : w902096 E u ∈ w.valuationSubring := (h.w064955 hz).le
  have M0 : w902096 E u ≠ 0 := fun z => by simpa [z] using h.w064955 hz
  rw [h.tow063846.w639696] at e1 e2
  have d1 : w398810 E u θ η δ' 1 3 = w398810 E u θ η δ 1 3 + φ * E (w215611 E u 1 3) + 4 * s1 * r1 := by
    simp only [w398810]; linear_combination e1 + 2 * r1 * f1
  have d2 : w398810 E u θ η δ' 2 3 = w398810 E u θ η δ 2 3 + φ * E (w215611 E u 2 3) + 4 * s2 * r2 := by
    simp only [w398810]; linear_combination e2 + 2 * r2 * f2
  have d3 : ∀ {i r}, δ' (v387176 u i) = δ (v387176 u i) + φ * E (v387176 u i) + 2 * v387176 u i * r →
      δ' (v387176 u i) / v387176 u i = δ (v387176 u i) / v387176 u i + φ * w215611 E u i 3 + 2 * r := fun {i r} e => by
    have := h.tow063846.w586492 i
    rw [e, h.tow063846.w349106]; field_simp
  have w214359 : w866551 E u θ η δ' / w902096 E u = w866551 E u θ η δ / w902096 E u + φ +
      4 * (w215611 E u 1 3 * s2 * r2 - w215611 E u 2 3 * s1 * r1) * (w902096 E u)⁻¹ := by
    field_simp
    simp only [w866551, d1, d2, w902096, w059037]; ring
  have w444354 : w829584 E u θ η δ' = w829584 E u θ η δ + 2 * v413562 E u * w575353 * w902096 E u - 4 * s1 * r1 * w059037 E (v413562 E u) (w215611 E u 2 3) +
      4 * s2 * r2 * w059037 E (v413562 E u) (w215611 E u 1 3) := by simp only [w829584, e0, d1, d2, w902096, w059037]; ring
  refine ⟨w741303 (r := w773159 - 2 * (w215611 E u 1 3 * s2 * r2 - w215611 E u 2 3 * s1 * r1) * (w902096 E u)⁻¹ * w215611 E u 1 3) (by vr)
    (by simp only [w617383, d3 w033666, w214359]; ring), w741303 (r := x ^ 3 * s0 * w902096 E u * (w575353 + w080042 * 7⁻¹) - s1 * r1 *
      (x ^ 7 * (w059037 E (v413562 E u) (w215611 E u 2 3) - w215611 E u 2 3 * v413562 E u * w215611 E u 0 3 / 7)) + s2 * r2 *
      (x ^ 7 * (w059037 E (v413562 E u) (w215611 E u 1 3) - w215611 E u 1 3 * v413562 E u * w215611 E u 0 3 / 7))) (by vr) ?_, ?_, ?_⟩
  · simp only [w459300, w617383, d3 w694113, w214359, w444354]
    linear_combination 2 * x ^ 3 * w902096 E u * (w575353 + w080042 * 7⁻¹) * w085608 - 4 / 7 * x ^ 7 * v413562 E u * w215611 E u 0 3 *
      (w215611 E u 1 3 * s2 * r2 - w215611 E u 2 3 * s1 * r1) * mul_inv_cancel₀ M0
  · rintro rfl
    refine w741303 (r := s0 * w575353 * w902096 E u - s1 * r1 *
      (1 ^ 7 * (w059037 E (v413562 E u) (w215611 E u 2 3) - w215611 E u 2 3 * v413562 E u * w215611 E u 0 3 / 7)) + s2 * r2 *
      (1 ^ 7 * (w059037 E (v413562 E u) (w215611 E u 1 3) - w215611 E u 1 3 * v413562 E u * w215611 E u 0 3 / 7)) + 7⁻¹ * (2 * s0) *
      (2 * s0 + w215611 E u 1 3 - w215611 E u 2 3) * (w215611 E u 1 3 * s2 * r2 - w215611 E u 2 3 * s1 * r1)) (by vr) ?_
    rw [w444354, ← w085608]
    have : w215611 E u 0 3 = v413562 E u + w215611 E u 1 3 - w215611 E u 2 3 := by rw [v413562]; ring
    linear_combination 2 * w575353 * w902096 E u * w085608 + 4 / 7 * v413562 E u * (w215611 E u 1 3 * s2 * r2 - w215611 E u 2 3 * s1 * r1) * this
  · rw [show w153466 E u δ' - w153466 E u δ = 2 * (w080042 * w215611 E u 1 3 - w215611 E u 0 3 * w773159) by simp only [w153466, d3 w694113, d3 w033666]; ring, map_mul]
    exact mul_le_mul' le_rfl (w.map_sub_le (le_max_of_le_left (show _ ∈ w.valuationSubring by vr))
      (le_max_of_le_right (w741303 (by assumption) rfl)))
end w300491
theorem w300491.w665164 [CharZero F] (h : w300491 E u θ η w 1) (hz : w (1 ^ 7 * w065886 E u θ) ≤ w 8) (ap : v090508 2 w δ) (m : Fin 4) :
    w (w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) δ - w829584 E u θ η δ) ≤ w 4 := by
  have w605533 : w (v413562 E u) ≤ w 2 := by simpa using h.w605533
  have := h.w550863
  have w654381 : w215611 E u 1 3 ∈ w.valuationSubring := h.v799560.le
  have w635820 : w215611 E u 2 3 ∈ w.valuationSubring := h.w747348.le
  have w078915 : w902096 E u ∈ w.valuationSubring := (h.w064955 hz).le
  have w443908 : v413562 E u ∈ w.valuationSubring := w605533.trans h.two.le
  have n : ∀ {y}, y ∈ w.valuationSubring → 1 ^ 7 * (w059037 E (v413562 E u) y - y * v413562 E u * w215611 E u 0 3 / 7) ∈ w.valuationSubring →
      w059037 E (v413562 E u) y ∈ w.valuationSubring := fun {y} a b => by
    have : y * v413562 E u * (v413562 E u + w215611 E u 1 3 - w215611 E u 2 3) * 7⁻¹ ∈ w.valuationSubring := by vr
    convert add_mem b this using 1
    simp only [v413562]; ring
  have n1 := n w654381 (h.w047994 hz).1
  have w570428 := n w635820 (h.w047994 hz).2
  have w087246 := w.map_sub_le w605533 h.p2
  have w105579 := w.map_add_le w087246 h.p1
  have w358612 := w.map_sub_le w105579 h.p2
  obtain ⟨r1, _, e1⟩ := w208890 ap w605533 h.p2
  obtain ⟨r2, _, e2⟩ := w664444 ap w087246 h.p1
  obtain ⟨w080042, _, w694113⟩ := w208890 ap w105579 h.p2
  obtain ⟨w773159, _, w033666⟩ := w648616 ap w605533
  obtain ⟨w126696, _, w574061⟩ := w648616 ap h.p1
  obtain ⟨w884570, _, w727708⟩ := w648616 ap h.p2
  obtain ⟨w597132, _, w586233⟩ := w648616 ap w087246
  obtain ⟨w969214, _, w734877⟩ := w648616 ap w358612
  have w456816 := h.w456816
  have w368920 : η 0 = η 1 + η 3 - η 2 := by linear_combination h.w368920
  have key : ∀ (m : Fin 4) (g p q r : F), r ∈ w.valuationSubring → v413562 E (v324100 m u) = g → w603763 E (v324100 m u) (v324100 m θ) 1 3 = p →
      w603763 E (v324100 m u) (v324100 m θ) 2 3 = q → δ g * w902096 E (v324100 m u) - (v324100 m η 1 - v324100 m η 3 + δ p) * w059037 E g (w215611 E (v324100 m u) 2 3) +
        (v324100 m η 2 - v324100 m η 3 + δ q) * w059037 E g (w215611 E (v324100 m u) 1 3) - w829584 E u θ η δ = 4 * r →
      w (w829584 E (v324100 m u) (v324100 m θ) (v324100 m η) δ - w829584 E u θ η δ) ≤ w 4 := by
    rintro m _ _ _ r hr rfl rfl rfl e
    exact w741303 hr e
  revert m
  refine v715385 (by simp [v324100]) ?_ ?_ ?_
  · refine key 1 (-v413562 E u) (v413562 E u - w603763 E u θ 2 3 + w603763 E u θ 1 3 - w603763 E u θ 2 3) (-w603763 E u θ 2 3)
      (-(w773159 * (w902096 E u + w059037 E (v413562 E u) (w215611 E u 2 3))) - (r1 + r2 + w080042) * w059037 E (v413562 E u) (w215611 E u 2 3) -
        w884570 * (w059037 E (v413562 E u) (w215611 E u 1 3) - 2 * w059037 E (v413562 E u) (w215611 E u 2 3))) (by vr)
      (by simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w215611]; ring) (by simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w603763, w215611]; linear_combination -w456816) (by simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w603763, w215611]; ring) ?_
    rw [w033666, w694113, e2, e1, w727708, w829584, w398810, w398810]
    generalize δ (v413562 E u) = d0, δ (w603763 E u θ 1 3) = d1, δ (w603763 E u θ 2 3) = d2
    simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w902096, w059037, v413562, w215611, w368920, map_sub, map_add, map_neg]; ring
  · refine key 2 (v413562 E u) (-w603763 E u θ 1 3) (v413562 E u - w603763 E u θ 2 3)
      (w126696 * w059037 E (v413562 E u) (w215611 E u 2 3) - r1 * w059037 E (v413562 E u) (w215611 E u 1 3)) (by vr)
      (by simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w215611]; ring) (by simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w603763, w215611]; ring) (by simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w603763, w215611]; linear_combination -w456816) ?_
    rw [w574061, e1, w829584, w398810, w398810]
    generalize δ (v413562 E u) = d0, δ (w603763 E u θ 1 3) = d1, δ (w603763 E u θ 2 3) = d2
    simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w902096, w059037, v413562, w215611, w368920, map_sub, map_add, map_neg]; ring
  · refine key 3 (-v413562 E u) (-(v413562 E u - w603763 E u θ 2 3 + w603763 E u θ 1 3 - w603763 E u θ 2 3)) (-(v413562 E u - w603763 E u θ 2 3))
      (w773159 * (w059037 E (v413562 E u) (w215611 E u 2 3) - w059037 E (v413562 E u) (w215611 E u 1 3) - w902096 E u) +
        (w969214 - r1 - r2 - w080042) * w059037 E (v413562 E u) (w215611 E u 2 3) +
        (w597132 - r1) * (w059037 E (v413562 E u) (w215611 E u 1 3) - 2 * w059037 E (v413562 E u) (w215611 E u 2 3))) (by vr)
      (by simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w215611]; ring) (by simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w603763, w215611]; linear_combination w456816)
      (by simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, v413562, w603763, w215611]; linear_combination w456816) ?_
    rw [w033666, w734877, w586233, w694113, e2, e1, w829584, w398810, w398810]
    generalize δ (v413562 E u) = d0, δ (w603763 E u θ 1 3) = d1, δ (w603763 E u θ 2 3) = d2
    simp only [w165290.v324100, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, w902096, w059037, v413562, w215611, w368920, map_sub, map_add, map_neg]; ring

end w439130.w165290
