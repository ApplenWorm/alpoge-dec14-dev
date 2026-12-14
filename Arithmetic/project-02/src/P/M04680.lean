import P.M86133

noncomputable section

namespace w439130.w893729.v234420

namespace w262614

open w902588 Filter Polynomial

section w767388

variable {I : Type} (L : Filter I) {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] (Φ : ∀ i, F₀ → F i) (X₀ : Frame k₀ F₀)
  (D : ∀ i, Derivation k (F i) (F i))

def w767388 (f : F₀) : Prop := ∀ᶠ i in L, D i (Φ i f) = Φ i (X₀.D f) * D i (Φ i X₀.x)

variable {L Φ} (hΦ : w722995 L Φ)
include hΦ

theorem w052427 {a b : F₀} (ha : w767388 L Φ X₀ D a) (hb : w767388 L Φ X₀ D b) : w767388 L Φ X₀ D (a + b) := by
  filter_upwards [ha, hb, hΦ.add a b, hΦ.add (X₀.D a) (X₀.D b)] with i h1 h2 h3 h4
  rw [h3, map_add, h1, h2, map_add X₀.D, h4]
  ring

theorem w739556 {a b : F₀} (ha : w767388 L Φ X₀ D a) (hb : w767388 L Φ X₀ D b) : w767388 L Φ X₀ D (a * b) := by
  filter_upwards [ha, hb, hΦ.mul a b, hΦ.add (a * X₀.D b) (b * X₀.D a), hΦ.mul a (X₀.D b),
    hΦ.mul b (X₀.D a)] with i h1 h2 h3 h4 h5 w911673
  rw [h3, Derivation.leibniz, Derivation.leibniz X₀.D, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    h4, h5, w911673, h1, h2]
  ring

theorem w855094 {φ : I → k₀ → k} (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) (c : k₀) :
    w767388 L Φ X₀ D (algebraMap k₀ F₀ c) := by
  filter_upwards [hc c, hΦ.v665726] with i h1 h2
  rw [h1, Derivation.map_algebraMap, Derivation.map_algebraMap, h2, zero_mul]

theorem w143897 : w767388 L Φ X₀ D X₀.x := by
  filter_upwards [hΦ.one] with i h1
  rw [X₀.hD, h1, one_mul]

theorem w353300 (s : Finset ℕ) (g : ℕ → F₀) (f : F₀) :
    ∀ᶠ i in L, Φ i (∑ j ∈ s, g j * f ^ j) = ∑ j ∈ s, Φ i (g j) * Φ i f ^ j := by
  filter_upwards [hΦ.v201049 s g fun j => f ^ j, (eventually_all_finset s).mpr fun j _ => hΦ.pow f j]
    with i h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun j hj => by rw [h2 j hj]

theorem w960422 (s : Finset ℕ) (c : ℕ → F₀) (f : F₀) (hc : ∀ j ∈ s, w767388 L Φ X₀ D (c j))
    (h0 : ∑ j ∈ s, c j * f ^ j = 0) (h1 : ∑ j ∈ s, c j * j * f ^ (j - 1) ≠ 0) : w767388 L Φ X₀ D f := by
  set A := ∑ j ∈ s, c j * j * f ^ (j - 1) with hA
  set B := ∑ j ∈ s, X₀.D (c j) * f ^ j with hB
  have hD : B + A * X₀.D f = 0 := by
    calc B + A * X₀.D f = ∑ j ∈ s, (X₀.D (c j) * f ^ j + c j * j * f ^ (j - 1) * X₀.D f) := by
          rw [hA, hB, Finset.sum_mul, ← Finset.sum_add_distrib]
      _ = ∑ j ∈ s, X₀.D (c j * f ^ j) := Finset.sum_congr rfl fun j _ => by
          rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
          ring
      _ = 0 := by rw [← map_sum, h0, map_zero]
  filter_upwards [hΦ.v915263 h1, (eventually_all_finset s).mpr hc, w353300 hΦ s c f, hΦ.v665726,
    w353300 hΦ s (fun j => X₀.D (c j)) f, hΦ.add B (A * X₀.D f), hΦ.mul A (X₀.D f),
    hΦ.v201049 s (fun j => c j * j) fun j => f ^ (j - 1),
    (eventually_all_finset s).mpr fun j _ => hΦ.mul (c j) (j : F₀),
    (eventually_all_finset s).mpr fun j _ => hΦ.natCast j,
    (eventually_all_finset s).mpr fun j _ => hΦ.pow f (j - 1)] with i e1 e2 w694113 w033666 w574061 w727708 w586233 w734877 w089285 w931234 w341140
  have w575353 : ∑ j ∈ s, Φ i (c j) * Φ i f ^ j = 0 := by rw [← w694113, h0, w033666]
  have r1 := congrArg (D i) w575353
  rw [map_sum, map_zero] at r1
  have r2 : ∑ j ∈ s, D i (Φ i (c j) * Φ i f ^ j) =
      Φ i B * D i (Φ i X₀.x) + Φ i A * D i (Φ i f) := by
    rw [w574061, hA, w734877, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      e2 j hj, w089285 j hj, w931234 j hj, w341140 j hj]
    ring
  have w080042 : Φ i B + Φ i A * Φ i (X₀.D f) = 0 := by rw [← w586233, ← w727708, hD, w033666]
  rw [r2] at r1
  apply mul_left_cancel₀ e1
  have : Φ i B = -(Φ i A * Φ i (X₀.D f)) := eq_neg_of_add_eq_zero_left w080042
  rw [this] at r1
  linear_combination r1

theorem w560699 {φ : I → k₀ → k} (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) {a : F₀}
    (ha : w767388 L Φ X₀ D a) : w767388 L Φ X₀ D a⁻¹ := by
  by_cases h : a = 0
  · simpa [h] using w855094 X₀ D hΦ hc 0
  · refine w960422 X₀ D hΦ (Finset.range 2) (fun j => if j = 0 then -1 else a) a⁻¹ (fun j _ => ?_) ?_ ?_
    · split_ifs
      · simpa using w855094 X₀ D hΦ hc (-1)
      · exact ha
    · simp [Finset.sum_range_succ, mul_inv_cancel₀ h]
    · simpa [Finset.sum_range_succ] using h

def w102065 {φ : I → k₀ → k} (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) :
    IntermediateField k₀ F₀ where
  carrier := {f | w767388 L Φ X₀ D f}
  mul_mem' := w739556 X₀ D hΦ
  one_mem' := by simpa using w855094 X₀ D hΦ hc 1
  add_mem' := w052427 X₀ D hΦ
  zero_mem' := by simpa using w855094 X₀ D hΦ hc 0
  algebraMap_mem' := w855094 X₀ D hΦ hc
  inv_mem' _ ha := w560699 X₀ D hΦ hc ha

theorem w096066 [w030724 k₀ F₀] (hP : w653838) {φ : I → k₀ → k}
    (hc : ∀ c, ∀ᶠ i in L, Φ i (algebraMap k₀ F₀ c) = algebraMap k (F i) (φ i c)) (f : F₀) :
    w767388 L Φ X₀ D f := by
  have hx : ∀ c : k₀, X₀.x ≠ algebraMap k₀ F₀ c := fun c h => by
    have h1 := X₀.hD
    rw [h, Derivation.map_algebraMap] at h1
    exact zero_ne_one h1
  have := (hP k₀ F₀ X₀.x hx).1
  have hK : IntermediateField.adjoin k₀ {X₀.x} ≤ w102065 X₀ D hΦ hc :=
    IntermediateField.adjoin_simple_le_iff.mpr (w143897 X₀ D hΦ)
  have hint : IsIntegral (IntermediateField.adjoin k₀ {X₀.x}) f := IsIntegral.of_finite _ f
  have : CharZero k₀ := w030724.w734117 (F := F₀)
  have : CharZero F₀ := (RingHom.charZero_iff (algebraMap k₀ F₀).injective).mp inferInstance
  have : CharZero (IntermediateField.adjoin k₀ {X₀.x}) :=
    (RingHom.charZero_iff (algebraMap (IntermediateField.adjoin k₀ {X₀.x}) F₀).injective).mpr inferInstance
  have hsep := PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  set q := (minpoly (IntermediateField.adjoin k₀ {X₀.x}) f).map
    (algebraMap (IntermediateField.adjoin k₀ {X₀.x}) F₀) with hq
  refine w960422 X₀ D hΦ q.support q.coeff f (fun j _ => ?_) ?_ ?_
  · rw [hq, Polynomial.coeff_map]
    exact hK (Subtype.property _)
  · have h0 : q.eval f = 0 := by rw [hq, eval_map_algebraMap, minpoly.aeval]
    rwa [eval_eq_sum, Polynomial.sum_def] at h0
  · have h1 : q.derivative.eval f ≠ 0 := by
      rw [hq, derivative_map, eval_map_algebraMap]
      exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ f)
    rwa [derivative_eval, Polynomial.sum_def] at h1

end w767388

end w262614

theorem w001969 : w546834 := by
  intro hL I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ w941772 X₀ D f
  exact w262614.w096066 X₀ D w941772.hom hL.w438562 w941772.comm f

end w439130.w893729.v234420
