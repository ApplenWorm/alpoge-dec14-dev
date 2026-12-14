import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

namespace w256261

theorem w968328 {K : Type} [Field K] (α A B C E : K)
    (h1 : (A ^ 2 + B ^ 2) ^ 2 = (α * C * E) ^ 2) (h2 : (C ^ 2 + E ^ 2) ^ 2 = (α * A * B) ^ 2) :
    ∃ B' C' : K, B' ^ 8 = B ^ 8 ∧ C' ^ 8 = C ^ 8 ∧ A ^ 2 + B' ^ 2 = α * C' * E ∧
      C' ^ 2 + E ^ 2 = α * A * B' := by
  obtain ⟨C', hC', e1⟩ : ∃ C' : K, C' ^ 2 = C ^ 2 ∧ A ^ 2 + B ^ 2 = α * C' * E := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact ⟨C, rfl, h⟩
    · exact ⟨-C, by ring, by rw [h]; ring⟩
  obtain ⟨B', hB', e2⟩ : ∃ B' : K, B' ^ 2 = B ^ 2 ∧ C' ^ 2 + E ^ 2 = α * A * B' := by
    rw [hC']
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact ⟨B, rfl, h⟩
    · exact ⟨-B, by ring, by rw [h]; ring⟩
  refine ⟨B', C', ?_, ?_, ?_, e2⟩
  · rw [show B' ^ 8 = (B' ^ 2) ^ 4 by ring, hB']; ring
  · rw [show C' ^ 8 = (C' ^ 2) ^ 4 by ring, hC']; ring
  · rw [hB']; exact e1

theorem w085426 {K : Type} [Field K] [IsAlgClosed K] (e p q d i : K) (hi : i ^ 2 = -1)
    (hpq : p * q = d ^ 2) :
    ∃ A B : K, A ^ 4 = e * p ∧ B ^ 4 = e * q ∧ A ^ 2 * B ^ 2 = -(e * d) := by
  obtain ⟨A, hA⟩ := IsAlgClosed.exists_pow_nat_eq (e * p) (by norm_num : 0 < 4)
  obtain ⟨B, hB⟩ := IsAlgClosed.exists_pow_nat_eq (e * q) (by norm_num : 0 < 4)
  have hsq : (A ^ 2 * B ^ 2) ^ 2 = (e * d) ^ 2 := by
    linear_combination B ^ 4 * hA + e * p * hB + e ^ 2 * hpq
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · refine ⟨A, i * B, hA, ?_, ?_⟩
    · linear_combination (i ^ 2 - 1) * B ^ 4 * hi + hB
    · linear_combination A ^ 2 * B ^ 2 * hi - h
  · exact ⟨A, B, hA, hB, h⟩

end w256261

theorem w256261 : w565876 := by
  intro w116842 K _ _ _ u hsum w340610
  obtain ⟨j, hj⟩ := w340610
  have hvs : ∑ i, (u ∘ v137121 j) i = 0 := by
    simp only [Function.comp]
    rw [Equiv.sum_comp (v137121 j) u]
    exact hsum
  obtain ⟨c, hc⟩ := (w116842 K (u ∘ v137121 j)).1 ⟨hvs, hj⟩
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by norm_num : 0 < 4)
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 2)
  suffices H : ∃ A B C E : K, A ^ 8 = u (v137121 j 0) ∧ B ^ 8 = u (v137121 j 1) ∧
      C ^ 8 = -u (v137121 j 2) ∧ E ^ 8 = -u (v137121 j 3) ∧
      (A ^ 2 + B ^ 2) ^ 2 = (α * C * E) ^ 2 ∧ (C ^ 2 + E ^ 2) ^ 2 = (α * A * B) ^ 2 by
    obtain ⟨A, B, C, E, h0, h1, h2, h3, w087246, w105579⟩ := H
    obtain ⟨B', C', hB', hC', e1, e2⟩ := w256261.w968328 α A B C E w087246 w105579
    exact ⟨v137121 j, α, A, B', C', E, hα, h0, hB'.trans h1, hC'.trans h2, h3, e1, e2⟩
  have w573381 : ∀ k, u (v137121 j k) = (u ∘ v137121 j) k := fun k => rfl
  simp only [w573381]
  rcases hc with hc | ⟨P, hP, hc⟩
  · obtain ⟨A, B, hA, hB, hAB⟩ := w256261.w085426 e 1 1 1 i hi (by ring)
    obtain ⟨C, hC⟩ := IsAlgClosed.exists_pow_nat_eq (-(α ^ 2 * e)) (by norm_num : 0 < 4)
    rw [hc]
    refine ⟨A, B, C, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
      linear_combination (A ^ 4 + e) * hA + he
    · simp
      linear_combination (B ^ 4 + e) * hB + he
    · simp
      linear_combination (C ^ 4 - α ^ 2 * e) * hC + e ^ 2 * hα + 2 * he
    · simp
    · linear_combination hA + hB + 2 * hAB
    · linear_combination hC - α ^ 2 * hAB
  · obtain ⟨x, y⟩ := P
    have hP' : y ^ 2 = x ^ 3 + x + 2 := hP
    obtain ⟨A, B, hA, hB, hAB⟩ := w256261.w085426 e (x ^ 2 + 3 - 2 * y) (x ^ 2 + 3 + 2 * y)
      ((x - 1) ^ 2) i hi (by linear_combination (-4) * hP')
    obtain ⟨E, hE⟩ := IsAlgClosed.exists_pow_nat_eq (-4 * α ^ 2 * e) (by norm_num : 0 < 4)
    obtain ⟨C, hC⟩ := IsAlgClosed.exists_pow_nat_eq (-(x + 1) * E ^ 2 / 2) (by norm_num : 0 < 2)
    have w067852 : C ^ 8 = (x + 1) ^ 4 * (E ^ 4) ^ 2 / 16 := by
      rw [show C ^ 8 = (C ^ 2) ^ 4 by ring, hC]; ring
    have w957510 : E ^ 8 = 32 * c := by
      rw [show E ^ 8 = (E ^ 4) ^ 2 by ring, hE]
      linear_combination 16 * e ^ 2 * hα + 32 * he
    rw [hc]
    refine ⟨A, B, C, E, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [v477196]
      linear_combination (A ^ 4 + e * (x ^ 2 + 3 - 2 * y)) * hA + (x ^ 2 + 3 - 2 * y) ^ 2 * he
    · simp [v477196]
      linear_combination (B ^ 4 + e * (x ^ 2 + 3 + 2 * y)) * hB + (x ^ 2 + 3 + 2 * y) ^ 2 * he
    · simp [v477196]
      rw [w067852, hE]
      linear_combination (x + 1) ^ 4 * e ^ 2 * hα + 2 * (x + 1) ^ 4 * he
    · simp [v477196]
      linear_combination w957510
    · linear_combination hA + hB + 2 * hAB - α ^ 2 * E ^ 2 * hC + α ^ 2 * (x + 1) / 2 * hE
        - 2 * (x + 1) * e * hα
    · linear_combination (C ^ 2 - (x + 1) / 2 * E ^ 2 + 2 * E ^ 2) * hC
        + ((1 - x) / 2) ^ 2 * hE - α ^ 2 * hAB

end w439130.w242815
