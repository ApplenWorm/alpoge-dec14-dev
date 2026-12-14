import P.M73269

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

theorem w391811 {L : Type} [Field L] (O : ValuationSubring L) {x y u c w : L}
    (hy : y ≠ 0) (hu : u ≠ 0)
    (h : O.valuation x * O.valuation u ≤ O.valuation c * O.valuation y) :
    O.valuation (x / y * w) ≤ O.valuation (c * w / u) := by
  have e1 : x / y * w = (x * u) * (w / (y * u)) := by field_simp
  have e2 : c * w / u = (c * y) * (w / (y * u)) := by field_simp
  rw [e1, e2, map_mul, map_mul O.valuation (c * y), map_mul, map_mul]
  exact mul_le_mul_left h _

theorem w257479 {L : Type} [Field L] (D : Derivation ℤ L L) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : L) = 0 := by
  rw [← Nat.cast_ofNat]; exact Derivation.map_natCast D n

theorem w682160 : w498032 := by
  intro L _ D O t x y hy0 hy w911673 ht hx
  have w887369 : y ^ 2 = (4 * x ^ 2 - 4 * x + 3) * ((t : L) * (x - 1) ^ 2 + x * (x + 2)) *
      ((t : L) * ((x - 1) * (x - 3)) + x ^ 2) := by
    rw [hy]; simp [v220501, map_ofNat]
  set v := O.valuation with w573381
  set w087246 : L := 4 * x ^ 2 - 4 * x + 3 with w094685
  set w105579 : L := (t : L) * (x - 1) ^ 2 + x * (x + 2) with w423175
  set w358612 : L := (t : L) * ((x - 1) * (x - 3)) + x ^ 2 with hq3
  have w538510 : x ∈ O := O.mem_of_valuation_le_one _ hx.le
  have w686547 : (t : L) ∈ O := intCast_mem O t
  have hle : ∀ a ∈ O, v a ≤ 1 := fun a ha => (O.valuation_le_one_iff a).2 ha
  have h23 : v 2 * v 3 = 1 := by
    rw [← map_mul]; norm_num; exact w911673
  have w558977 : v 2 ≤ 1 := hle _ (ofNat_mem O 2)
  have w771970 : v 3 ≤ 1 := hle _ (ofNat_mem O 3)
  have h2 : v 2 = 1 := le_antisymm w558977 (h23 ▸ mul_le_of_le_one_right' w771970)
  have h3 : v 3 = 1 := by rw [h2, one_mul] at h23; exact h23
  have w551736 : x ∈ Subfield.closure ({x, y} : Set L) := Subfield.subset_closure (by simp)
  have w055687 : v w087246 = 1 := by
    have e : w087246 = 3 + x * (4 * x - 4) := by rw [w094685]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ ?_, h3]
    rw [h3, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _ (by
      exact sub_mem (mul_mem (ofNat_mem O 4) w538510) (ofNat_mem O 4)))) hx
  have w713276 : ∀ a, y ^ 2 = a → a ≠ 0 := fun a ha h0 => hy0 (by rw [h0] at ha; simpa using ha)
  have w348889 : w105579 ≠ 0 := fun h0 => w713276 _ w887369 (by rw [h0]; ring)
  have w237292 : w358612 ≠ 0 := fun h0 => w713276 _ w887369 (by rw [h0]; ring)
  have hyv : v y ^ 2 = v w105579 * v w358612 := by
    rw [← map_pow, w887369, map_mul, map_mul, w055687, one_mul]
  rcases le_or_gt (v x ^ 2) (v w358612) with hA | hB
  ·
    refine ⟨w105579, ?_, ?_⟩
    · exact add_mem (mul_mem (intCast_mem _ t) (pow_mem (sub_mem w551736 (one_mem _)) 2))
        (mul_mem w551736 (add_mem w551736 (ofNat_mem _ 2)))
    have hD : D w105579 = (2 * (t : L) * (x - 1) + 2 * x + 2) * D x := by
      rw [w423175]
      simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
        Derivation.map_intCast, Derivation.map_one_eq_zero, smul_eq_mul, w257479 D 2]
      push_cast; ring
    rw [hD]
    apply w391811 O hy0 w348889
    have hc : v (2 * (t : L) * (x - 1) + 2 * x + 2) = 1 := by
      have e : 2 * (t : L) * (x - 1) + 2 * x + 2 = 2 + (x * 2 + (t : L) * (2 * (x - 1))) := by
        ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, h2]
      rw [h2]
      apply Valuation.map_add_lt
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' w558977) hx
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right'
          (hle _ (mul_mem (ofNat_mem O 2) (sub_mem w538510 (one_mem O))))) ht
    rw [hc, one_mul]
    apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
    rw [mul_pow, hyv]
    have w587184 : v w105579 ≤ 1 := hle _ (add_mem (mul_mem w686547 (pow_mem (sub_mem w538510 (one_mem O)) 2))
      (mul_mem w538510 (add_mem w538510 (ofNat_mem O 2))))
    calc v x ^ 2 * v w105579 ^ 2 = v w105579 * (v x ^ 2 * v w105579) := by rw [sq (v w105579), mul_left_comm]
      _ ≤ v w105579 * v w358612 := mul_le_mul_right (le_trans (mul_le_of_le_one_right' w587184) hA) _
  ·
    have hx0 : x ≠ 0 := by
      intro h0; rw [h0, map_zero, zero_pow two_ne_zero] at hB; exact not_lt_zero hB
    have hvx : 0 < v x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
    have hxx : v x ^ 2 < v x := pow_lt_self_of_lt_one₀ hvx hx one_lt_two
    have htx : v (t : L) < v x := by
      by_contra hc'
      have hc : v x ≤ v (t : L) := not_lt.mp hc'
      have hvt : 0 < v (t : L) := lt_of_lt_of_le hvx hc
      have e : w358612 = 3 * (t : L) + (x ^ 2 + (t : L) * (x * (x - 4))) := by rw [hq3]; ring
      have hs : v (x ^ 2 + (t : L) * (x * (x - 4))) < v (3 * (t : L)) := by
        rw [map_mul, h3, one_mul]
        apply Valuation.map_add_lt
        · rw [map_pow]; exact lt_of_lt_of_le hxx hc
        · rw [map_mul]
          refine lt_of_le_of_lt (mul_le_mul_right (?_ : v (x * (x - 4)) ≤ v x) _)
            (mul_lt_of_lt_one_right hvt hx)
          rw [map_mul]; exact mul_le_of_le_one_right' (hle _ (sub_mem w538510 (ofNat_mem O 4)))
      have w315721 : v w358612 = v (t : L) := by
        rw [e, Valuation.map_add_eq_of_lt_left _ hs, map_mul, h3, one_mul]
      have hlt := lt_of_lt_of_le (lt_trans hB hxx) hc
      rw [← w315721] at hlt
      exact lt_irrefl _ hlt
    have hc : v (2 * x + (t : L) * (2 * x - 4)) = v x := by
      rw [Valuation.map_add_eq_of_lt_left _ ?_, map_mul, h2, one_mul]
      rw [map_mul, map_mul, h2, one_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right'
        (hle _ (sub_mem (mul_mem (ofNat_mem O 2) w538510) (ofNat_mem O 4)))) htx
    have w323682 : v w105579 = v x := by
      have e : w105579 = 2 * x + (x ^ 2 + (t : L) * (x - 1) ^ 2) := by rw [w423175]; ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, map_mul, h2, one_mul]
      rw [map_mul, h2, one_mul]
      apply Valuation.map_add_lt
      · rw [map_pow]; exact hxx
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right'
          (hle _ (pow_mem (sub_mem w538510 (one_mem O)) 2))) htx
    refine ⟨w358612, ?_, ?_⟩
    · exact add_mem (mul_mem (intCast_mem _ t)
        (mul_mem (sub_mem w551736 (one_mem _)) (sub_mem w551736 (ofNat_mem _ 3)))) (pow_mem w551736 2)
    have hD : D w358612 = (2 * x + (t : L) * (2 * x - 4)) * D x := by
      rw [hq3]
      simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
        Derivation.map_intCast, Derivation.map_one_eq_zero, smul_eq_mul, w257479 D 3]
      push_cast; ring
    rw [hD]
    apply w391811 O hy0 w237292
    rw [hc]
    refine mul_le_mul_right ?_ _
    apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
    rw [hyv, w323682, sq]
    exact mul_le_mul_left (le_of_lt (lt_trans hB hxx)) _

end w439130.w705092.w113691
