import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w986194

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]


lemma w926864 (j : K →ₐ[κ] κ⸨X⸩) {z : K} (hz : z ≠ 0) : (j z⁻¹).order = -(j z).order := by
  have h1 : j z ≠ 0 := (map_ne_zero j).mpr hz
  have h2 : j z⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hz)
  have := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hz, map_one, HahnSeries.order_one] at this
  omega

def ring (j : K →ₐ[κ] κ⸨X⸩) : ValuationSubring K where
  carrier := {z | 0 ≤ (j z).order}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    rcases eq_or_ne (j a) 0 with h1 | h1
    · simp [h1]
    rcases eq_or_ne (j b) 0 with h2 | h2
    · simp [h2]
    rw [HahnSeries.order_mul h1 h2]; omega
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    rcases eq_or_ne (j a + j b) 0 with h | h
    · simp [h]
    exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [HahnSeries.order_neg] using ha
  mem_or_inv_mem' z := by
    rcases eq_or_ne z 0 with rfl | hz
    · left; simp
    show 0 ≤ (j z).order ∨ 0 ≤ (j z⁻¹).order
    rw [w926864 j hz]; omega

lemma w696531 {j : K →ₐ[κ] κ⸨X⸩} {z : K} : z ∈ ring j ↔ 0 ≤ (j z).order := Iff.rfl

lemma w517037 (c : κ) : algebraMap κ κ⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

lemma w156329 (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : algebraMap κ K c ∈ ring j := by
  rw [w696531, AlgHom.commutes, w517037]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [HahnSeries.order_C]

lemma w701755 (P : ValuationSubring K) {z : K} (hz : z ≠ 0) : P.valuation z < 1 ↔ z⁻¹ ∉ P := by
  rw [← P.valuation_le_one_iff, map_inv₀, not_le,
    one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz))]

lemma w797217 {j : K →ₐ[κ] κ⸨X⸩} {z : K} (hz : z ≠ 0) :
    (ring j).valuation z < 1 ↔ 0 < (j z).order := by
  rw [w701755 _ hz, w696531, w926864 j hz]; omega

lemma w077304 {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z = 1) : (j z).order = 0 := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have h1 : z ∈ ring j := (ring j).mem_of_valuation_le_one _ h.le
  have h2 : z⁻¹ ∈ ring j := (ring j).mem_of_valuation_le_one _ (by rw [map_inv₀, h, inv_one])
  rw [w696531] at h1 h2; rw [w926864 j hz] at h2; omega

lemma w065379 {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z < 1) : (j z).coeff 0 = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  exact HahnSeries.coeff_eq_zero_of_lt_order ((w797217 hz).mp h)

lemma w384727 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : w115927 j x y a b) :
    (ring j).valuation (x - algebraMap κ K a) < 1 := by
  have : j (x - algebraMap κ K a) = HahnSeries.single 1 1 := by
    rw [map_sub, hj.1, AlgHom.commutes]; ring
  have hz : x - algebraMap κ K a ≠ 0 := by
    intro h; rw [h, map_zero] at this
    exact one_ne_zero (HahnSeries.single_eq_zero_iff.mp this.symm)
  rw [w797217 hz, this, HahnSeries.order_single one_ne_zero]; norm_num

lemma w219605 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : w115927 j x y a b) :
    (ring j).valuation (y - algebraMap κ K b) < 1 := by
  rcases eq_or_ne (y - algebraMap κ K b) 0 with h | hz
  · rw [h, map_zero]; exact zero_lt_one
  rw [w797217 hz]
  have hm : 0 ≤ (j (y - algebraMap κ K b)).order :=
    sub_mem (w696531.mpr hj.2.1.ge) (w156329 j b)
  have hc : (j (y - algebraMap κ K b)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, w517037, HahnSeries.coeff_sub, hj.2.2.1, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have w713276 : j (y - algebraMap κ K b) ≠ 0 := (map_ne_zero j).mpr hz
  rcases hm.lt_or_eq with h | h
  · exact h
  · exfalso; apply w713276; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc


section
variable {P : ValuationSubring K}

lemma w153970 {z : K} (h : z ∈ P) : P.valuation z ≤ 1 := (P.valuation_le_one_iff _).mpr h

lemma w494408 (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ} (hc : c ≠ 0) :
    P.valuation (algebraMap κ K c) = 1 := by
  apply le_antisymm (w153970 (hκ c))
  have h := w153970 (hκ c⁻¹)
  rw [map_inv₀, map_inv₀] at h
  have w713276 : P.valuation (algebraMap κ K c) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hc)
  exact (inv_le_one₀ (zero_lt_iff.mpr w713276)).mp h

lemma w314426 (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {c : κ} (hc : c ≠ 0)
    (h : P.valuation (z - algebraMap κ K c) < 1) : P.valuation z = 1 := by
  rw [Valuation.map_eq_of_sub_lt _ (h.trans_eq (w494408 hκ hc).symm), w494408 hκ hc]

lemma w194796 {a A : K} (ha : P.valuation a < 1) (hA : A ∈ P) : P.valuation (a * A) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (w153970 hA)) ha

lemma w893955 {s : K} (h : s ^ 2 ∈ P) : s ∈ P := by
  rcases P.mem_or_inv_mem s with hs | hs
  · exact hs
  rcases eq_or_ne s 0 with rfl | h0
  · exact P.zero_mem
  have : s = s ^ 2 * s⁻¹ := by field_simp
  rw [this]; exact mul_mem h hs

lemma w139621 {s b : K} (h : P.valuation (s ^ 2 - b ^ 2) < 1) (hs : s ∈ P) (hb : b ∈ P) :
    P.valuation (s - b) < 1 ∨ P.valuation (s + b) < 1 := by
  rw [show s ^ 2 - b ^ 2 = (s - b) * (s + b) by ring, map_mul] at h
  by_contra hc
  simp only [not_or, not_lt] at hc
  have h1 : P.valuation (s - b) = 1 := le_antisymm (w153970 (sub_mem hs hb)) hc.1
  have h2 : P.valuation (s + b) = 1 := le_antisymm (w153970 (add_mem hs hb)) hc.2
  rw [h1, h2, one_mul] at h; exact lt_irrefl _ h

lemma w713358 (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} (hz : z ∈ P) (p : κ[X]) :
    aeval z p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hκ c) (pow_mem hz n)

lemma w292765 (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {a : κ} (w138866 : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (p : κ[X]) :
    P.valuation (aeval z p - algebraMap κ K (p.eval a)) < 1 := by
  obtain ⟨r, hr⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a) (p := p)
  have h := congrArg (aeval z) hr
  simp only [map_sub, map_mul, aeval_C, aeval_X] at h
  rw [h]; exact w194796 hz (w713358 hκ w138866 r)

lemma w164154 (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} {p : κ[X]} (w138866 : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : s ^ 2 = aeval z p) (hb : b ^ 2 = p.eval a) :
    s ∈ P ∧ (P.valuation (s - algebraMap κ K b) < 1 ∨ P.valuation (s + algebraMap κ K b) < 1) := by
  have hsP : s ∈ P := w893955 (hs ▸ w713358 hκ w138866 p)
  refine ⟨hsP, w139621 ?_ hsP (hκ b)⟩
  rw [← map_pow, hb, hs]; exact w292765 hκ w138866 hz p

lemma w022252 (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} (w138866 : z ∈ P) (hsP : s ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : P.valuation (s - algebraMap κ K b) < 1)
    (p q : κ[X]) :
    P.valuation (aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b)) < 1 := by
  have : aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b) =
      (aeval z p - algebraMap κ K (p.eval a)) + ((aeval z q - algebraMap κ K (q.eval a)) * s +
        (s - algebraMap κ K b) * algebraMap κ K (q.eval a)) := by
    simp only [map_add, map_mul]; ring
  rw [this]
  exact Valuation.map_add_lt _ (w292765 hκ w138866 hz p)
    (Valuation.map_add_lt _ (w194796 (w292765 hκ w138866 hz q) hsP) (w194796 hs (hκ _)))

end


def w716020 (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) * X ^ 4 - C (18 * t ^ 2 - 12 * t + 2) * X ^ 3 +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X + C (6 * t ^ 2)

def w794754 (t : κ) : κ[X] := C (2 * t - 2) * X - C (2 * t)

def w096610 (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) - C (18 * t ^ 2 - 12 * t + 2) * X +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X ^ 3 + C (6 * t ^ 2) * X ^ 4

def w523171 (t : κ) : κ[X] := C (2 * t - 2) - C (2 * t) * X

abbrev v952775 (t : κ) (x y : K) : K := aeval x (w716020 t) + aeval x (-w794754 t) * y

abbrev v748064 (t : κ) (x y : K) : K := aeval x (w716020 t) + aeval x (w794754 t) * y

lemma w468549 (t : κ) (x : K) : aeval x (v220501 t) = (4 * x ^ 2 - 4 * x + 3) *
    (algebraMap κ K t * (x - 1) ^ 2 + x * (x + 2)) *
      (algebraMap κ K t * ((x - 1) * (x - 3)) + x ^ 2) := by
  simp only [v220501, map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, map_one]

lemma w689127 (t : κ) : v220501 t = C (4 * t ^ 2 + 8 * t + 4) * X ^ 6 +
    C (-28 * t ^ 2 - 24 * t + 4) * X ^ 5 + C (75 * t ^ 2 + 6 * t - 5) * X ^ 4 +
    C (-106 * t ^ 2 + 28 * t + 6) * X ^ 3 + C (88 * t ^ 2 - 36 * t) * X ^ 2 +
    C (-42 * t ^ 2 + 18 * t) * X + C (9 * t ^ 2) := by
  simp only [v220501, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring

lemma w569773 (t : κ) : (v220501 t).coeff 6 = 4 * (t + 1) ^ 2 := by
  rw [w689127]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num; ring

lemma w673644 (t : κ) (x y : K) :
    v738330 (algebraMap κ K t) x y = v952775 t x y / ((algebraMap κ K t - 3) ^ 2 * x ^ 4) := by
  simp only [v738330, v952775, w716020, w794754, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  ring

lemma v812545 (t : κ) (x y : K) (hy : y ^ 2 = aeval x (v220501 t)) :
    v952775 t x y * v748064 t x y = (algebraMap κ K t - 3) ^ 2 * (3 * algebraMap κ K t - 1) ^ 2 * x ^ 4 *
      (x - 1) ^ 4 := by
  rw [w468549] at hy
  simp only [v952775, v748064, w716020, w794754, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  linear_combination (-((2 * algebraMap κ K t - 2) * x - 2 * algebraMap κ K t) ^ 2) * hy

lemma v720834 (t : κ) (x y : K) (hx : x ≠ 0) (ht : algebraMap κ K t - 3 ≠ 0) :
    v738330 (algebraMap κ K t) x y * (algebraMap κ K t - 3) ^ 2 =
      aeval x⁻¹ (w096610 t) + aeval x⁻¹ (-w523171 t) * (y / x ^ 3) := by
  rw [w673644]
  simp only [v952775, w716020, w794754, w096610, w523171, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  field_simp
  try ring

lemma w487426 (w911673 : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) : (12 : κ) ≠ 0 := by
  have : (12 : κ) = 2 * 6 := by norm_num
  rw [this]; exact mul_ne_zero h2 w911673

lemma v357555 (t : κ) : (w716020 t).eval 0 + (-w794754 t).eval 0 * (3 * t) = 12 * t ^ 2 := by
  simp [w716020, w794754]; ring
lemma e2 (t : κ) : (w716020 t).eval 0 + (w794754 t).eval 0 * -(3 * t) = 12 * t ^ 2 := by
  simp [w716020, w794754]; ring
lemma w694113 (t : κ) : (w716020 t).eval 1 + (-w794754 t).eval 1 * 3 = 12 := by
  simp [w716020, w794754]; ring
lemma w033666 (t : κ) : (w716020 t).eval 1 + (w794754 t).eval 1 * -3 = 12 := by
  simp [w716020, w794754]; ring
lemma w574061 (t : κ) : (w096610 t).eval 0 + (-w523171 t).eval 0 * (2 * (t + 1)) = (t - 3) ^ 2 := by
  simp [w096610, w523171]; ring
lemma w727708 (t : κ) : (w096610 t).eval 0 + (-w523171 t).eval 0 * -(2 * (t + 1)) = (3 * t - 1) ^ 2 := by
  simp [w096610, w523171]; ring


lemma v232594 (j : K →ₐ[κ] κ⸨X⸩) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (j (a * b)).order = (j a).order + (j b).order := by
  rw [map_mul]; exact HahnSeries.order_mul ((map_ne_zero j).mpr ha) ((map_ne_zero j).mpr hb)

lemma v182947 (j : K →ₐ[κ] κ⸨X⸩) (a : K) (n : ℕ) : (j (a ^ n)).order = n • (j a).order := by
  rw [map_pow, HahnSeries.order_pow]

lemma w621130 (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : (j (algebraMap κ K c)).order = 0 := by
  rw [AlgHom.commutes, w517037, HahnSeries.order_C]

lemma w134340 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : w115927 j x y a b) :
    (j (x - algebraMap κ K a)).order = 1 := by
  rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]

lemma w110235 {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h0 : 0 ≤ (j z).order) (hc : (j z).coeff 0 = 0) :
    (ring j).valuation z < 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [map_zero]; exact zero_lt_one
  rw [w797217 hz]
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso; apply (map_ne_zero j).mpr hz; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc

lemma w334164 (j : K →ₐ[κ] κ⸨X⸩) (V : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ V)
    (hV : ∀ z ∈ V, 0 ≤ (j z).order) {z : K} (hz : 0 ≤ (j z).order) : z ∈ V := by
  by_contra hzV
  have w333658 : z ≠ 0 := fun h => hzV (h ▸ V.zero_mem)
  have hw : z⁻¹ ∈ V := (V.mem_or_inv_mem z).resolve_left hzV
  have hw1 : V.valuation z⁻¹ < 1 := by rw [w701755 V (inv_ne_zero w333658), inv_inv]; exact hzV
  have w472461 : (j z⁻¹).order = 0 := by
    have := hV _ hw; rw [w926864 j w333658] at this ⊢; omega
  have hc0 : (j z⁻¹).coeff 0 ≠ 0 := by
    rw [← w472461]; exact fun h =>
      ((map_ne_zero j).mpr (inv_ne_zero w333658)) (HahnSeries.coeff_order_eq_zero.mp h)
  set c := (j z⁻¹).coeff 0 with hc
  have he1 : V.valuation (z⁻¹ - algebraMap κ K c) = 1 :=
    w314426 hκ (neg_ne_zero.mpr hc0) (by rwa [map_neg, sub_neg_eq_add, sub_add_cancel])
  have he0 : z⁻¹ - algebraMap κ K c ≠ 0 := by
    intro h; rw [h, map_zero] at he1; exact zero_ne_one he1
  have hinv : (z⁻¹ - algebraMap κ K c)⁻¹ ∈ V :=
    V.mem_of_valuation_le_one _ (by rw [map_inv₀, he1, inv_one])
  have h1 := hV _ hinv
  rw [w926864 j he0] at h1
  have hm : 0 ≤ (j (z⁻¹ - algebraMap κ K c)).order :=
    sub_mem (show z⁻¹ ∈ ring j from w472461.ge) (w156329 j c)
  have hcc : (j (z⁻¹ - algebraMap κ K c)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, w517037, HahnSeries.coeff_sub, ← hc, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have h2 := (w797217 he0).mp (w110235 hm hcc)
  omega


lemma w942246 (t : κ) (x y : K) (hy : y ^ 2 = aeval x (v220501 t))
    (hT : algebraMap κ K t - 3 ≠ 0) (hx : x ≠ 0) (hc : v748064 t x y ≠ 0) :
    v738330 (algebraMap κ K t) x y = (3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4 / v748064 t x y := by
  rw [w673644, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 4 hx)) hc]
  linear_combination v812545 t x y hy

lemma v187697 (t : κ) (x y : K) (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
    (w911673 : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) (w846707 : t ≠ 0) (w342257 : 3 * t - 1 ≠ 0)
    (w000344 : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hy : y ^ 2 = aeval x (v220501 t))
    (hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (v220501 t)))
    (hi : P.valuation (x - algebraMap κ K 1) < 1 → P.valuation (y - algebraMap κ K (-3)) < 1 →
      False)
    (hj : P.valuation (x - algebraMap κ K 0) < 1 → P.valuation (y - algebraMap κ K (3 * t)) < 1 →
      False) :
    v738330 (algebraMap κ K t) x y ∈ P ∧ (v738330 (algebraMap κ K t) x y)⁻¹ ∈ P := by
  have eT : algebraMap κ K t - 3 = algebraMap κ K (t - 3) := by rw [map_sub, map_ofNat]
  have w956284 : 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) := by
    rw [map_sub, map_mul, map_ofNat, map_one]
  have hT : algebraMap κ K t - 3 ≠ 0 := by rw [eT]; exact (_root_.map_ne_zero _).mpr w000344
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by rw [w956284]; exact (_root_.map_ne_zero _).mpr w342257
  have w525842 : P.valuation (algebraMap κ K t - 3) = 1 := by rw [eT]; exact w494408 hκ w000344
  have w392283 : P.valuation (3 * algebraMap κ K t - 1) = 1 := by rw [w956284]; exact w494408 hκ w342257
  have hN := v812545 t x y hy
  have w728137 : v952775 t x y * v748064 t x y ≠ 0 := by
    rw [hN]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  have hcon : v748064 t x y ≠ 0 := right_ne_zero_of_mul w728137
  have hc1 := w942246 t x y hy hT hx0 hcon
  have w009678 : (v738330 (algebraMap κ K t) x y)⁻¹ =
      (algebraMap κ K t - 3) ^ 2 * x ^ 4 / v952775 t x y := by rw [w673644, inv_div]
  have hc3 : (v738330 (algebraMap κ K t) x y)⁻¹ =
      v748064 t x y / ((3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4) := by rw [hc1, inv_div]
  have w246785 : algebraMap κ K t ∈ P := hκ t
  by_cases hxP : x ∈ P
  · have w883883 : y ∈ P := w893955 (hy ▸ w713358 hκ hxP _)
    have w523638 : v952775 t x y ∈ P := add_mem (w713358 hκ hxP _) (mul_mem (w713358 hκ hxP _) w883883)
    have w714464 : v748064 t x y ∈ P := add_mem (w713358 hκ hxP _) (mul_mem (w713358 hκ hxP _) w883883)
    have w948251 : x - 1 ∈ P := sub_mem hxP P.one_mem
    constructor
    · rcases (w153970 hxP).lt_or_eq with hlt | heq
      · have w961844 : P.valuation (x - algebraMap κ K 0) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := w164154 hκ hxP w961844 hy (b := 3 * t) (by simp [v220501]; ring)
        rcases hb with hb | hb
        · exact (hj w961844 hb).elim
        · have hb' : P.valuation (y - algebraMap κ K (-(3 * t))) <   1 := by
            rwa [map_neg, sub_neg_eq_add]
          have := w022252 hκ hxP w883883 w961844 hb' (w716020 t) (w794754 t)
          rw [e2] at this
          have w573381 := w314426 hκ (mul_ne_zero (w487426 w911673 h2) (pow_ne_zero 2 w846707)) this
          rw [hc1]; apply P.mem_of_valuation_le_one; rw [map_div₀,   w573381, div_one]
          exact w153970 (mul_mem (pow_mem (sub_mem (mul_mem (ofNat_mem P 3) w246785) P.one_mem) 2)
            (pow_mem w948251 4))
      · rw [w673644]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, w525842, heq]; simpa using w153970 w523638
    · rcases (w153970 w948251).lt_or_eq with hlt | heq
      · have w132172 : P.valuation (x - algebraMap κ K 1) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := w164154 hκ hxP w132172 hy (b := 3) (by simp [v220501]; norm_num)
        rcases hb with hb | hb
        · have := w022252 hκ hxP w883883 w132172 hb (w716020 t) (-w794754 t)
          rw [w694113] at this
          have w573381 := w314426 hκ (w487426 w911673 h2) this
          rw [w009678]; apply P.mem_of_valuation_le_one; rw [map_div₀, w573381, div_one]
          exact w153970 (mul_mem (pow_mem (sub_mem w246785 (ofNat_mem P 3)) 2) (pow_mem hxP 4))
        · exact (hi w132172 (by rwa [map_neg, sub_neg_eq_add])).elim
      · rw [hc3]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, w392283, heq]; simpa using w153970 w714464
  · have hu : x⁻¹ ∈ P := (P.mem_or_inv_mem x).resolve_left hxP
    have hu1 : P.valuation (x⁻¹ - algebraMap κ K 0) < 1 := by
      rw [map_zero, sub_zero, w701755 P (inv_ne_zero hx0), inv_inv]; exact hxP
    have w055743 : (2 * (t + 1)) ^ 2 = (reflect 6 (v220501 t)).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), w569773]; ring
    obtain ⟨hwP, hb⟩ := w164154 hκ hu hu1 hw w055743
    have hinf := v720834 t x y hx0 hT
    have key : P.valuation (v738330 (algebraMap κ K t) x y) = 1 := by
      have w291978 : P.valuation ((algebraMap κ K t - 3) ^ 2) = 1 := by rw [map_pow, w525842, one_pow]
      rcases hb with hb | hb
      · have := w022252 hκ hu hwP hu1 hb (w096610 t) (-w523171 t)
        rw [w574061, ← hinf] at this
        have h := w314426 hκ (pow_ne_zero 2 w000344) this
        rwa [map_mul, w291978, mul_one] at h
      · have hb' : P.valuation (y / x ^ 3 - algebraMap κ K (-(2 * (t + 1)))) < 1 := by
          rwa [map_neg, sub_neg_eq_add]
        have := w022252 hκ hu hwP hu1 hb' (w096610 t) (-w523171 t)
        rw [w727708, ← hinf] at this
        have h := w314426 hκ (pow_ne_zero 2 w342257) this
        rwa [map_mul, w291978, mul_one] at h
    exact ⟨P.mem_of_valuation_le_one _ key.le,
      P.mem_of_valuation_le_one _ (by rw [map_inv₀, key, inv_one])⟩


lemma w548865 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : w115927 j x y a b) : x ∈ ring j := by
  have : x = (x - algebraMap κ K a) + algebraMap κ K a := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (w384727 hj).le) (w156329 j a)

lemma w472990 {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : w115927 j x y a b) : y ∈ ring j := by
  have : y = (y - algebraMap κ K b) + algebraMap κ K b := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (w219605 hj).le) (w156329 j b)

lemma w241110 (t : κ) (x y : K) (hy : y ^ 2 = aeval x (v220501 t)) (w342257 : 3 * t - 1 ≠ 0)
    (w000344 : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) : v952775 t x y ≠ 0 ∧ v748064 t x y ≠ 0 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr w000344
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by
    rw [show 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) by
      rw [map_sub, map_mul, map_ofNat, map_one]]
    exact (_root_.map_ne_zero _).mpr w342257
  have w728137 : v952775 t x y * v748064 t x y ≠ 0 := by
    rw [v812545 t x y hy]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  exact ⟨left_ne_zero_of_mul w728137, right_ne_zero_of_mul w728137⟩

lemma w177660 (t : κ) (x y : K) (i : K →ₐ[κ] κ⸨X⸩) (hi : w115927 i x y 1 (-3)) (w911673 : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (w342257 : 3 * t - 1 ≠ 0) (w000344 : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0)
    (hy : y ^ 2 = aeval x (v220501 t)) : (i (v738330 (algebraMap κ K t) x y)).order = 4 := by
  have hcon := (w241110 t x y hy w342257 w000344 hx0 hx1).2
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr w000344
  have := w022252 (w156329 i) (w548865 hi) (w472990 hi) (w384727 hi) (w219605 hi) (w716020 t) (w794754 t)
  rw [w033666] at this
  have w573381 := w077304 (w314426 (w156329 i) (w487426 w911673 h2) this)
  have hc : v738330 (algebraMap κ K t) x y =
      algebraMap κ K ((3 * t - 1) ^ 2) * (x - algebraMap κ K 1) ^ 4 * (v748064 t x y)⁻¹ := by
    rw [w942246 t x y hy hT hx0 hcon]
    simp only [map_pow, map_sub, map_mul, map_ofNat, map_one]
    ring
  have w132172 : x - algebraMap κ K 1 ≠ 0 := by rwa [map_one]
  rw [hc, v232594 i (mul_ne_zero ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 w342257))
    (pow_ne_zero 4 w132172)) (inv_ne_zero hcon), v232594 i ((_root_.map_ne_zero _).mpr
    (pow_ne_zero 2 w342257)) (pow_ne_zero 4 w132172), w926864 i hcon, v182947, w621130, w134340 hi, w573381]
  norm_num

lemma w123219 (t : κ) (x y : K) (j : K →ₐ[κ] κ⸨X⸩) (hj : w115927 j x y 0 (3 * t)) (w911673 : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (w846707 : t ≠ 0) (w000344 : t - 3 ≠ 0) (hx0 : x ≠ 0) :
    (j (v738330 (algebraMap κ K t) x y)).order = -4 := by
  have := w022252 (w156329 j) (w548865 hj) (w472990 hj) (w384727 hj) (w219605 hj) (w716020 t) (-w794754 t)
  rw [v357555] at this
  have w920957 : (ring j).valuation (v952775 t x y) = 1 :=
    w314426 (w156329 j) (mul_ne_zero (w487426 w911673 h2) (pow_ne_zero 2 w846707)) this
  have hnum : v952775 t x y ≠ 0 := fun h => by rw [h, map_zero] at w920957; exact zero_ne_one w920957
  have w573381 := w077304 w920957
  have hc0 : algebraMap κ K ((t - 3) ^ 2) ≠ 0 := (_root_.map_ne_zero _).mpr (pow_ne_zero 2 w000344)
  have hx' : x - algebraMap κ K 0 ≠ 0 := by rwa [map_zero, sub_zero]
  have hD : algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4 ≠ 0 :=
    mul_ne_zero hc0 (pow_ne_zero 4 hx')
  have hc : v738330 (algebraMap κ K t) x y =
      v952775 t x y * (algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4)⁻¹ := by
    rw [w673644, div_eq_mul_inv]
    simp only [map_pow, map_sub, map_ofNat, map_zero, sub_zero]
  rw [hc, v232594 j hnum (inv_ne_zero hD), w926864 j hD, v232594 j hc0 (pow_ne_zero 4 hx'),
    w621130, v182947, w134340 hj, w573381]
  norm_num


lemma w516484 (t : κ) (x y : K) (q : K →ₐ[κ] κ⸨X⸩) (hq : w115927 q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (w000344 : t - 3 ≠ 0) (hx0 : x ≠ 0) : (q (v738330 (algebraMap κ K t) x y)).order = 0 ∧
      (q (v738330 (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr w000344
  have hinf := v720834 t x y hx0 hT
  have := w022252 (w156329 q) (w548865 hq) (w472990 hq) (w384727 hq) (w219605 hq) (w096610 t) (-w523171 t)
  rw [w574061, ← hinf] at this
  have h1 : (ring q).valuation (v738330 (algebraMap κ K t) x y - algebraMap κ K 1) < 1 := by
    have e : v738330 (algebraMap κ K t) x y - algebraMap κ K 1 = (v738330 (algebraMap κ K t) x y *
        (algebraMap κ K t - 3) ^ 2 - algebraMap κ K ((t - 3) ^ 2)) *
          algebraMap κ K ((t - 3) ^ 2)⁻¹ := by
      rw [map_inv₀]; simp only [map_pow, map_sub, map_ofNat, map_one]; field_simp
    rw [e]; exact w194796 this (w156329 q _)
  have w573381 := w314426 (w156329 q) one_ne_zero h1
  refine ⟨w077304 w573381, ?_⟩
  have := w065379 h1
  rw [map_sub, AlgHom.commutes, w517037, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at this
  exact this

lemma w421986 (x g : K)
    (hg : ∀ V : ValuationSubring K, (∀ a, algebraMap κ K a ∈ V) → x ∈ V → g ∈ V) :
    IsIntegral (Algebra.adjoin κ {x}) g := by
  have hmem :
      g ∈ (integralClosure (Subring.closure (Set.range (algebraMap κ K) ∪ {x})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hg V (fun a => hV (Or.inl ⟨a, rfl⟩)) (hV (Or.inr rfl))
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

lemma w541207 {x : K} (hx : x ≠ 0) (f : κ[X]) {N : ℕ} (hf : f.natDegree ≤ N) :
    aeval x⁻¹ (reflect N f) = aeval x f * x⁻¹ ^ N := by
  let _ := invertibleOfNonzero hx
  have := eval₂_reflect_mul_pow (algebraMap κ K) x N f hf
  rw [invOf_eq_inv] at this
  simp only [aeval_def]
  rw [← this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]

lemma w439178 (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ}
    (h : P.valuation (algebraMap κ K c) < 1) : c = 0 := by
  by_contra hc; rw [w494408 hκ hc] at h; exact lt_irrefl _ h

lemma w808489 (x y h : K) (Q : K →ₐ[κ] κ⸨X⸩) (b : κ) (hQ : w115927 Q x⁻¹ (y / x ^ 3) 0 b)
    (hx0 : x ≠ 0) (w682728 : h ∈ ring Q) (p qq : κ[X]) (hpq : h * x ^ 2 = aeval x p + aeval x qq * y)
    (k : ℕ) (hp : p.natDegree ≤ k + 3) (hq : qq.natDegree ≤ k) :
    p.coeff (k + 3) + qq.coeff k * b = 0 := by
  have hκ := w156329 Q
  have e : h * x⁻¹ ^ (k + 1) =
      aeval x⁻¹ (reflect (k + 3) p) + aeval x⁻¹ (reflect k qq) * (y / x ^ 3) := by
    rw [w541207 hx0 p hp, w541207 hx0 qq hq, div_eq_mul_inv, ← inv_pow]
    have w960908 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    linear_combination x⁻¹ ^ (k + 3) * hpq - h * x⁻¹ ^ (k + 1) * (1 + x * x⁻¹) * w960908
  have h1 : (ring Q).valuation (h * x⁻¹ ^ (k + 1)) < 1 := by
    rw [show h * x⁻¹ ^ (k + 1) = (x⁻¹ - algebraMap κ K 0) * (x⁻¹ ^ k * h) by
      rw [map_zero, sub_zero]; ring]
    exact w194796 (w384727 hQ) (mul_mem (pow_mem (w548865 hQ) k) w682728)
  have h2 := w022252 hκ (w548865 hQ) (w472990 hQ) (w384727 hQ) (w219605 hQ) (reflect (k + 3) p) (reflect k qq)
  rw [← e] at h2
  have h3 := Valuation.map_sub_lt _ h1 h2
  rw [sub_sub_cancel] at h3
  have h4 := w439178 _ hκ h3
  simpa [← coeff_zero_eq_eval_zero, coeff_reflect] using h4


lemma w938749 (t : κ) (x y : K) (j j' q q' : K →ₐ[κ] κ⸨X⸩) (hj : w115927 j x y 0 (3 * t))
    (hj' : w115927 j' x y 0 (-(3 * t))) (hq : w115927 q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (hq' : w115927 q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1)))) (w911673 : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0)
    (w846707 : t ≠ 0) (w038255 : t + 1 ≠ 0) (hx0 : x ≠ 0)
    (hnorm : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f →
      ∃ p q : κ[X], f = aeval x p + aeval x q * y)
    (h : K) (hoff : w096939 j h) : (j h).order ≠ -1 ∧ (j h).order ≠ -2 := by
  suffices H : -2 ≤ (j h).order → (j h).order < 0 → False by
    constructor <;> intro e <;> exact H (by omega) (by omega)
  intro hlo hhi
  have w537968 : (j x).order = 1 := by simpa using w134340 hj
  have w285390 : (j x⁻¹).order = -1 := by rw [w926864 j hx0, w537968]
  have w767044 : h ≠ 0 := by rintro rfl; simp at hhi
  have hint : IsIntegral (Algebra.adjoin κ {x}) (h * x ^ 2) := by
    apply w421986
    intro V w213021 hxV
    by_cases hex : ∃ z ∈ V, (j z).order < 0
    · exact mul_mem (hoff V w213021 hex) (pow_mem hxV 2)
    · simp only [not_exists, not_and, not_lt] at hex
      apply w334164 j V w213021 hex
      rw [v232594 j w767044 (pow_ne_zero 2 hx0), v182947, w537968]; simp; omega
  obtain ⟨p, qq, hpq⟩ := hnorm _ hint
  have w404736 : ∀ Q : K →ₐ[κ] κ⸨X⸩, ∀ b, w115927 Q x⁻¹ (y / x ^ 3) 0 b → h ∈ ring Q := fun Q b hQ =>
    hoff (ring Q) (w156329 Q) ⟨x⁻¹, w548865 hQ, by rw [w285390]; norm_num⟩
  set k := max (p.natDegree - 3) qq.natDegree with hk
  have hp : p.natDegree ≤ k + 3 := by omega
  have w423175 : qq.natDegree ≤ k := le_max_right _ _
  have c1 := w808489 x y h q _ hq hx0 (w404736 q _ hq) p qq hpq k hp w423175
  have c2 := w808489 x y h q' _ hq' hx0 (w404736 q' _ hq') p qq hpq k hp w423175
  have w912812 : qq.coeff k = 0 := by
    have : qq.coeff k * (2 * (2 * (t + 1))) = 0 := by linear_combination c1 - c2
    rcases mul_eq_zero.mp this with e | e
    · exact e
    · exact absurd e (mul_ne_zero h2 (mul_ne_zero h2 w038255))
  have hpk : p.coeff (k + 3) = 0 := by rw [w912812, zero_mul, add_zero] at c1; exact c1
  have w985840 : qq = 0 := by
    by_contra w190203
    rcases le_or_gt (p.natDegree - 3) qq.natDegree with hle | hlt
    · have : k = qq.natDegree := max_eq_right hle
      rw [this] at w912812; exact w190203 (leadingCoeff_eq_zero.mp w912812)
    · have w809222 : k + 3 = p.natDegree := by have := max_eq_left hlt.le; omega
      rw [w809222] at hpk
      have hp0 := leadingCoeff_eq_zero.mp hpk
      rw [hp0, natDegree_zero] at hlt; omega
  have hp2 : p.natDegree ≤ 2 := by
    by_contra hgt
    have w809222 : k + 3 = p.natDegree := by rw [w985840, natDegree_zero] at hk; omega
    rw [w809222] at hpk
    have hp0 := leadingCoeff_eq_zero.mp hpk
    rw [hp0, natDegree_zero] at hgt; omega
  rw [w985840, map_zero, zero_mul, add_zero] at hpq
  have hpe : aeval x p = algebraMap κ K (p.coeff 0) +
      x * (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2)) := by
    conv_lhs => rw [as_sum_range' p 3 (by omega)]
    simp [Finset.sum_range_succ, aeval_monomial]; ring
  have hpq' := hpq.trans hpe
  have hyv : (ring j').valuation (y - algebraMap κ K (3 * t)) = 1 := by
    apply w314426 (w156329 j') (c := -(6 * t)) (neg_ne_zero.mpr (mul_ne_zero w911673 w846707))
    have := w219605 hj'
    convert this using 2
    simp only [map_neg, map_mul, map_ofNat]; ring
  have w865456 : y - algebraMap κ K (3 * t) ≠ 0 := fun e => by
    rw [e, map_zero] at hyv; exact zero_ne_one hyv
  have hjm : h ∈ ring j' := hoff (ring j') (w156329 j') ⟨(y - algebraMap κ K (3 * t))⁻¹,
    (ring j').mem_of_valuation_le_one _ (by rw [map_inv₀, hyv, inv_one]),
    by rw [w926864 j w865456]; have := (w797217 w865456).mp (w219605 hj); omega⟩
  have hxs : (ring j').valuation (x - algebraMap κ K 0) < 1 := w384727 hj'
  have hxP := w548865 hj'
  have hκ := w156329 j'
  have hxz : x - algebraMap κ K 0 = x := by rw [map_zero, sub_zero]
  have hc0 : p.coeff 0 = 0 := by
    apply w439178 (ring j') hκ
    have e : algebraMap κ K (p.coeff 0) = (x - algebraMap κ K 0) *
        (x * h - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) := by
      rw [hxz]; linear_combination -hpq'
    rw [e]
    exact w194796 hxs (sub_mem (mul_mem hxP hjm) (add_mem (hκ _) (mul_mem hxP (hκ _))))
  rw [hc0, map_zero, zero_add] at hpq'
  have hc1 : p.coeff 1 = 0 := by
    apply w439178 (ring j') hκ
    have h' : x * (h * x - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) = 0 := by
      linear_combination hpq'
    have h'' := (mul_eq_zero.mp h').resolve_left hx0
    have e : algebraMap κ K (p.coeff 1) =
        (x - algebraMap κ K 0) * (h - algebraMap κ K (p.coeff 2)) := by
      rw [hxz]; linear_combination -h''
    rw [e]; exact w194796 hxs (sub_mem hjm (hκ _))
  rw [hc1, map_zero, zero_add] at hpq'
  have w270960 : h = algebraMap κ K (p.coeff 2) := by
    have : x ^ 2 * (h - algebraMap κ K (p.coeff 2)) = 0 := by linear_combination hpq'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx0))
  rw [w270960, w621130] at hhi; exact lt_irrefl _ hhi


theorem v044035 (w512925 : w625153) (pop : w376600) (t : κ) (x y : K)
    (ht : 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0) (hH : w160444 (v220501 t) x y) :
    (∃ i j : K →ₐ[κ] κ⸨X⸩, w239251 i j 4 (v738330 (algebraMap κ K t) x y) ∧
      ∀ h, w096939 j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧
      ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧ (q (v738330 (algebraMap κ K t) x y)).order = 0 ∧
        (q (v738330 (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have w911673 : (6 : κ) ≠ 0 := left_ne_zero_of_mul ht
  have hc := right_ne_zero_of_mul ht
  have w000344 : t - 3 ≠ 0 := right_ne_zero_of_mul hc
  have hc' := left_ne_zero_of_mul hc
  have w342257 : 3 * t - 1 ≠ 0 := right_ne_zero_of_mul hc'
  have w120835 := left_ne_zero_of_mul hc'
  have w038255 : t + 1 ≠ 0 := right_ne_zero_of_mul w120835
  have w846707 : t ≠ 0 := left_ne_zero_of_mul w120835
  have h2 : (2 : κ) ≠ 0 := by
    intro e; apply w911673; rw [show (6 : κ) = 2 * 3 by norm_num, e, zero_mul]
  have h3 : (3 : κ) ≠ 0 := by
    intro e; apply w911673; rw [show (6 : κ) = 2 * 3 by norm_num, e, mul_zero]
  have good := (w512925.w297097 κ t w911673).1 hc
  have hsep := good.2.1
  have w842001 : 0 < (v220501 t).natDegree := by rw [good.2.2.1]; norm_num
  have w603763 := w512925.w187014 κ K (v220501 t) x y h2 hsep w842001 hH
  have rev := w512925.reverse κ K 2 (v220501 t) good
  have w837062 := rev.2.2 x y hH
  have w169152 := w512925.w187014 κ K _ _ _ h2 rev.1 rev.2.1 w837062
  have w831843 := w512925.normal κ K (v220501 t) x y h2 hsep w842001 hH
  have hx0 : x ≠ 0 := by rintro rfl; exact hH.1 isAlgebraic_zero
  have hx1 : x - 1 ≠ 0 := by
    intro e; apply hH.1; rw [sub_eq_zero.mp e]; exact isAlgebraic_one
  have hy := hH.2.1
  have hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (v220501 t)) := w837062.2.1
  have w055743 : ∀ s : κ, s ^ 2 = (2 * (t + 1)) ^ 2 →
      s ^ 2 = (reflect (2 * 2 + 2) (v220501 t)).eval 0 := by
    intro s hs
    show _ = (reflect 6 (v220501 t)).eval 0
    rw [hs, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), w569773]; ring
  obtain ⟨i, hi⟩ := w603763 1 (-3) (neg_ne_zero.mpr h3) (by simp [v220501]; norm_num)
  obtain ⟨j, hj⟩ := w603763 0 (3 * t) (mul_ne_zero h3 w846707) (by simp [v220501]; ring)
  obtain ⟨j', hj'⟩ :=
    w603763 0 (-(3 * t)) (neg_ne_zero.mpr (mul_ne_zero h3 w846707)) (by simp [v220501]; ring)
  obtain ⟨q, hq⟩ := w169152 0 (2 * (t + 1)) (mul_ne_zero h2 w038255) (w055743 _ rfl)
  obtain ⟨q', hq'⟩ :=
    w169152 0 (-(2 * (t + 1))) (neg_ne_zero.mpr (mul_ne_zero h2 w038255)) (w055743 _ (by ring))
  have hq3 : w115927 q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)) := hq
  have w620425 : w115927 q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1))) := hq'
  have w840499 := pop κ K (v220501 t) x y h2 hsep w842001 hH
  have hoff := fun (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
      (hPi : ∃ z ∈ P, (i z).order < 0) (w855329 : ∃ z ∈ P, (j z).order < 0) =>
    v187697 t x y P hκ w911673 h2 w846707 w342257 w000344 hx0 hx1 hy hw
      (fun h1 w860464 => by
        obtain ⟨z, hz, hlt⟩ := hPi
        exact absurd (w840499 i 1 (-3) hi P hκ h1 w860464 z hz) (not_le.mpr hlt))
      (fun h1 w860464 => by
        obtain ⟨z, hz, hlt⟩ := w855329
        exact absurd (w840499 j 0 (3 * t) hj P hκ h1 w860464 z hz) (not_le.mpr hlt))
  refine ⟨⟨i, j, ⟨⟨_, w134340 hi⟩, ⟨_, w134340 hj⟩, by norm_num, ?_, ?_,
    fun P hκ hPi w855329 => (hoff P hκ hPi w855329).1, fun P hκ hPi w855329 => (hoff P hκ hPi w855329).2⟩,
    fun h hh => w938749 t x y j j' q q' hj hj' hq3 w620425 w911673 h2 w846707 w038255 hx0
      (fun f hf => (w831843.2.2 f).2.mp hf) h hh⟩, q, ⟨_, w134340 hq⟩,
    (w516484 t x y q hq3 w000344 hx0).1, (w516484 t x y q hq3 w000344 hx0).2⟩
  · rw [w177660 t x y i hi w911673 h2 w342257 w000344 hx0 hx1 hy]; norm_num
  · rw [w123219 t x y j hj w911673 h2 w846707 w000344 hx0]; norm_num

end w986194

theorem w236401 : w301173 := by
  intro w512925 pop κ K _ _ _ t x y ht hH
  exact w986194.v044035 w512925 pop t x y ht hH

end w439130.w705092.w113691
