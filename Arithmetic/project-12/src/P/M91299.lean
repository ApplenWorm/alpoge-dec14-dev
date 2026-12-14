import P.M90298

noncomputable section
namespace w439130.w165290
open Classical w439130.w469703 w439130.w057554 w439130.w559789

macro "vr" : tactic => `(tactic| (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {v : Valuation F Γ}
theorem w377413 {x y : F} (h : v x ≤ v y) : ∃ r ∈ v.valuationSubring, x = y * r := by
  rcases eq_or_ne y 0 with rfl | n
  · exact ⟨0, zero_mem _, by simpa using h⟩
  · refine ⟨x / y, ?_, (mul_div_cancel₀ _ n).symm⟩
    show v _ ≤ 1
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 n))]
theorem w741303 {x y r : F} (hr : r ∈ v.valuationSubring) (h : x = y * r) : v x ≤ v y := by
  rw [h, map_mul]; exact mul_le_of_le_one_right' hr
theorem w786551 {x : F} (h : v x = 1) : x⁻¹ ∈ v.valuationSubring := by
  show v _ ≤ 1
  rw [map_inv₀, h, inv_one]
variable (w573381 : w877358 K v)
include w573381
theorem w931963 {g h : F} (w586492 : g ≠ 0) (h0 : h ≠ 0) : v g ≤ v h ↔ w875373 (v h) ≤ w875373 (v g) := by
  rw [w159508 (by simpa) (by simpa), w573381.1, w573381.1]; simp
theorem w714754 {g : F} : v g ≤ 1 ↔ 0 ≤ w875373 (v g) := by
  rcases eq_or_ne g 0 with rfl | n
  · simp [w802239]
  · simpa [w291038] using w931963 w573381 n one_ne_zero
theorem w827733 {g : F} (w586492 : g ≠ 0) (h : w875373 (v g) = 0) : v g = 1 :=
  w089301 (by simpa) one_ne_zero (by rw [w573381.1, w094607]) (by rw [h, w291038])
theorem w558340 (c : K) : algebraMap K F c ∈ v.valuationSubring := (w714754 w573381).2 (w573381.2 c).ge
theorem w522294 (n : ℕ) : (n : F)⁻¹ ∈ v.valuationSubring := by simpa using w558340 w573381 (n : K)⁻¹
theorem w846310 (h : ∀ g, D g ≠ 0 → (0 ≤ w875373 (v g) → 0 ≤ w875373 (v (D g))) ∧ -1 ≤ w875373 (v (D g)) - w875373 (v g)) (c : K) (g : F)
    (hg : g ∈ v.valuationSubring) : (c • D) g ∈ v.valuationSubring := by
  rw [Derivation.smul_apply, Algebra.smul_def]
  refine mul_mem (w558340 w573381 c) ?_
  rcases eq_or_ne (D g) 0 with z | z
  · rw [z]; exact zero_mem _
  · exact (w714754 w573381).2 ((h g z).1 ((w714754 w573381).1 hg))
variable [CharZero F] {t g : F} (ht : w875373 (v t) = 1) (hE : ∀ g ∈ v.valuationSubring, E g ∈ v.valuationSubring) (w586492 : g ≠ 0)
  {m : ℕ} (hm : w875373 (v g) = m)
include ht hE w586492 hm
omit [CharZero F] in
theorem v798554 : v t < 1 ∧ v g = v t ^ m ∧ (m = 0 → v407895 E g ∈ v.valuationSubring) ∧ t * v407895 E g ∈ v.valuationSubring ∧
    t * (m * E (v407895 E g) + v407895 E g ^ 2) ∈ v.valuationSubring := by
  have t0 : t ≠ 0 := fun z => by simp [z, w802239] at ht
  have t1 : v t < 1 := lt_of_not_ge fun z => by
    have := (w931963 w573381 one_ne_zero t0).1 (by rwa [map_one])
    rw [ht, map_one, w291038] at this; omega
  have w269608 : t ∈ v.valuationSubring := t1.le
  have e : v g = v t ^ m := w089301 (by simpa) (by simp [t0]) (by rw [← map_pow, w573381.1, w573381.1])
    (by rw [w650837 (by simpa), hm, ht, mul_one])
  obtain ⟨f, hf⟩ : ∃ f, g = t ^ m * f := ⟨g / t ^ m, (mul_div_cancel₀ _ (pow_ne_zero m t0)).symm⟩
  have w085608 : f ≠ 0 := right_ne_zero_of_mul (hf ▸ w586492)
  have f1 : v f = 1 := by
    rw [hf, map_mul, map_pow] at e
    exact mul_left_cancel₀ (pow_ne_zero m (v.ne_zero_iff.2 t0)) (e.trans (mul_one _).symm)
  have r1 : v407895 E f ∈ v.valuationSubring := by rw [v407895, div_eq_mul_inv]; exact mul_mem (hE f f1.le) (w786551 f1)
  have e1 : t * v407895 E g = m * E t + t * v407895 E f := by
    rw [hf, v407895, v407895, Derivation.leibniz, Derivation.leibniz_pow]
    rcases m with _ | m
    · simp
    · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]; field_simp; ring
  have e2 := congrArg E e1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, Derivation.map_natCast, mul_zero, add_zero] at e2
  have r2 := hE _ r1
  have w080042 := hE _ w269608
  have w773159 := hE _ w080042
  refine ⟨t1, e, fun z => ?_, by rw [e1]; vr, ?_⟩
  · rw [hf, z, pow_zero, one_mul]; exact r1
  · rw [show t * (m * E (v407895 E g) + v407895 E g ^ 2) = m * (m * E (E t) + t * E (v407895 E f) + 2 * v407895 E f * E t) + t * v407895 E f ^ 2 by
      linear_combination m * e2 + (v407895 E g + v407895 E f) * e1]
    vr
omit [CharZero F] in
theorem w055674 {β β' : F} (h1 : β ∈ v.valuationSubring) (h2 : β' ∈ v.valuationSubring) {n : ℕ} (hn : m = 0 ∨ n ≤ m) :
    v (g * (β * v407895 E g + β') ^ n) ≤ 1 := by
  obtain ⟨t1, e, a0, a1, -⟩ := v798554 w573381 ht hE w586492 hm
  have w269608 : t ∈ v.valuationSubring := t1.le
  rw [map_mul, e]
  rcases hn with rfl | hn
  · have := a0 rfl
    rw [pow_zero, one_mul]; exact (show _ ∈ v.valuationSubring by vr)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← map_pow, ← map_mul, show t ^ (n + k) * (β * v407895 E g + β') ^ n = t ^ k * (β * (t * v407895 E g) + t * β') ^ n by
      rw [show β * (t * v407895 E g) + t * β' = t * (β * v407895 E g + β') by ring, mul_pow]; ring]
    exact (show _ ∈ v.valuationSubring by vr)
theorem lead {X α β β' : F} (h0 : α ∈ v.valuationSubring) (h1 : β ∈ v.valuationSubring) (h2 : β' ∈ v.valuationSubring)
    (hX : X = α * (E (v407895 E g) + v407895 E g ^ 2 / 7) + β * v407895 E g + β') (hn : m = 0 ∨ 7 ≤ m) :
    v (g * X ^ 4) ≤ 1 ∧ (m ≠ 0 → v (g * X ^ 4) = 1 → m = 8) ∧ (m = 8 → v (g * (α * v407895 E g ^ 2 / 56) ^ 4) = 1 ∨
      v (g * X ^ 4) = 1 → v (X - α * v407895 E g ^ 2 / 56) < v (α * v407895 E g ^ 2 / 56) ∧ v α = 1 ∧ 1 < v (v407895 E g)) := by
  obtain ⟨t1, e, a0, a1, a2⟩ := v798554 w573381 ht hE w586492 hm
  have w269608 : t ∈ v.valuationSubring := t1.le
  have w550863 : (7 : F)⁻¹ ∈ v.valuationSubring := by simpa using w522294 w573381 7
  rcases hn with rfl | hn
  · have w747348 := a0 rfl
    have w583709 := hE _ w747348
    refine ⟨?_, fun z => (z rfl).elim, fun z => by omega⟩
    rw [map_mul, e, pow_zero, one_mul, hX, div_eq_mul_inv]; exact (show _ ∈ v.valuationSubring by vr)
  have w942729 := w522294 w573381 m
  have m0 : (m : F) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have w747348 : t * (X - α * v407895 E g ^ 2 * (7⁻¹ - (m : F)⁻¹)) ∈ v.valuationSubring := by
    rw [show t * (X - α * v407895 E g ^ 2 * (7⁻¹ - (m : F)⁻¹)) = α * (m : F)⁻¹ * (t * (m * E (v407895 E g) + v407895 E g ^ 2)) +
      β * (t * v407895 E g) + t * β' by rw [hX]; field_simp; ring]
    vr
  have sh : ∀ {k : ℕ} {Y : F}, Y ∈ v.valuationSubring → v (g * X ^ 4) = v (t ^ k * Y ^ 4) →
      v (g * X ^ 4) ≤ 1 ∧ (v (g * X ^ 4) = 1 → k = 0) := fun {k Y} hY z => by
    rw [z]
    refine ⟨show _ ∈ v.valuationSubring by vr, fun z' => by_contra fun w450000 => ?_⟩
    rw [map_mul, map_pow] at z'
    exact (mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le' t1 w450000) (pow_mem hY 4)).ne z'
  rcases hn.eq_or_lt with rfl | hn
  · rw [Nat.cast_ofNat, sub_self, mul_zero, sub_zero] at w747348
    obtain ⟨c1, c2⟩ := sh (k := 3) w747348 (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; ring)
    exact ⟨c1, fun _ z => by have := c2 z; omega, fun z => by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have w583709 : t ^ 2 * X ∈ v.valuationSubring := by
    have := add_mem (mul_mem w269608 w747348) (mul_mem (mul_mem h0 (pow_mem a1 2)) (sub_mem w550863 w942729))
    convert this using 1; ring
  obtain ⟨c1, c2⟩ := sh (k := k) w583709 (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; rw [pow_add]; ring)
  refine ⟨c1, fun _ z => by rw [c2 z], fun z h => ?_⟩
  rw [z] at e w747348
  rw [show α * v407895 E g ^ 2 * (7⁻¹ - ((8 : ℕ) : F)⁻¹) = α * v407895 E g ^ 2 / 56 by push_cast; ring] at w747348
  have t0 : 0 < v (t ^ 2) := zero_lt_iff.2 fun z => by
    rw [map_pow] at z
    rw [pow_eq_zero_iff two_ne_zero |>.1 z, w802239] at ht; omega
  have un : ∀ Y, v (g * Y ^ 4) = 1 → v (t ^ 2 * Y) = 1 := fun Y z =>
    (pow_eq_one_iff_of_nonneg zero_le' four_ne_zero).1 (by
      rw [← z, map_mul v g, e, ← map_pow, ← map_pow, ← map_mul]; congr 1; ring)
  have d1 : v (t ^ 2 * X - t ^ 2 * (α * v407895 E g ^ 2 / 56)) < 1 := by
    have := mul_lt_one_of_lt_of_le t1 w747348
    rw [← map_mul] at this
    exact (congrArg v (by ring)).trans_lt this
  have d2 : v (t ^ 2 * (α * v407895 E g ^ 2 / 56)) = 1 := h.elim (un _) fun z =>
    (v.map_eq_of_sub_lt (by rw [Valuation.map_sub_swap, un _ z]; exact d1)).trans (un _ z)
  have w953463 : (56 : F)⁻¹ ∈ v.valuationSubring := by simpa using w522294 w573381 56
  refine ⟨?_, le_antisymm h0 (d2.ge.trans (w741303 (r := (t * v407895 E g) ^ 2 * 56⁻¹) (by vr) (by ring))),
    lt_of_not_ge fun z => ?_⟩
  · rw [← d2, ← mul_sub, map_mul, map_mul v (t ^ 2)] at d1
    exact lt_of_mul_lt_mul_left d1 zero_le'
  · have z' : v407895 E g ∈ v.valuationSubring := z
    exact t1.not_ge (d2.ge.trans (w741303 (r := t * α * v407895 E g ^ 2 * 56⁻¹) (by vr) (by ring)))

end w439130.w165290
