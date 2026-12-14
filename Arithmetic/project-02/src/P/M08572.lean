import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

section w956429

open scoped ENNReal

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem w316863 {R : Set K} (O : ValuationSubring K)
    (hR : R ⊆ (O : Set K)) {ι : Type} [Fintype ι] {z : ι → K} (hz : ∀ l, O.valuation (z l) < 1)
    {w : K} (hw : w ∈ v814383 R z) : O.valuation w < 1 := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine Valuation.map_sum_lt _ one_ne_zero fun l _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hR (hc l)))).trans_lt (hz l)

theorem w130467 {X : v827334 L K} (Δ : w546665 X) {n : ℕ}
    {b : Fin (X.M + 1)} {q : PrimeSpectrum (X.w667821 b)} {z : Fin n → K}
    {ι : Fin Δ.count → Option (Fin n)} (hA : w669663 Δ b q z ι) (O : ValuationSubring K)
    (hO : X.w461946 b q ⊆ (O : Set K)) (j : Fin Δ.count)
    (hj : ∃ b', (∀ i, X.x i / X.x b' ∈ O) ∧ ∀ l, O.valuation (w399135 Δ b' j l) < 1) :
    ∃ i, ι j = some i ∧ O.valuation (z i) < 1 := by
  obtain ⟨b', -, hb'⟩ := hj
  have heq : ∀ l, O.valuation (w399135 Δ b j l) < 1 := by
    intro l
    have hr : X.x b' / X.x b ∈ O := hO (w784135 q (w752264 X b b'))
    have h : w399135 Δ b j l = w399135 Δ b' j l * (X.x b' / X.x b) ^ Δ.deg j := by
      have w055743 := X.x_ne b
      have w021028 := X.x_ne b'
      unfold w399135
      rw [div_pow, div_mul_div_comm, mul_comm (X.x b' ^ _) (X.x b ^ _),
        mul_div_mul_right _ _ (pow_ne_zero _ w021028)]
    rw [h, map_mul]
    refine (mul_le_of_le_one_right' ?_).trans_lt (hb' l)
    rw [map_pow]
    exact pow_le_one' ((O.valuation_le_one_iff _).2 hr) _
  have key : ∀ w, w ∈ v814383 (X.w461946 b q) ![(ι j).elim 1 z] → O.valuation w < 1 :=
    fun w hw => w316863 O hO heq (by rw [hA.ideal j]; exact hw)
  cases hi : ι j with
  | none =>
    have h1 := key 1 (by rw [hi]; simpa using w604169 q ![(1 : K)] 0)
    simp at h1
  | some i =>
    exact ⟨i, rfl, key (z i) (by rw [hi]; simpa using w604169 q ![z i] 0)⟩

theorem w917300 {n : ℕ} {z : Fin n → K}
    {D : Fin n → Derivation L K K} (hd : w101243 D z) (O : ValuationSubring K)
    (w886360 : ∀ a, ∀ w ∈ O, D a w ∈ O) {π : K} (hπ : w812490 O π) (i : Fin n)
    (hz : O.valuation (z i) < 1) : w812490 O (z i) := by
  have hD1 : D i (z i) = 1 := by rw [hd.1]; simp
  have w333658 : z i ≠ 0 := by
    rintro h
    rw [h, map_zero] at hD1
    exact zero_ne_one hD1
  have hle : O.valuation (z i) ≤ O.valuation π := (hπ.2 _).1 hz
  have heq : O.valuation (z i) = O.valuation π := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    have w452736 := hπ.1
    obtain ⟨h, w355847⟩ : ∃ h, z i = π * h := ⟨z i / π, by field_simp⟩
    have hh : O.valuation h < 1 := by
      refine lt_of_not_ge fun hc => ?_
      have : O.valuation π ≤ O.valuation (z i) := by
        rw [w355847, map_mul]
        exact le_mul_of_one_le_right' hc
      exact absurd hlt (not_lt.2 this)
    have w237831 := hπ.v277543
    have hmem : ∀ w, O.valuation w < 1 → w ∈ O := fun w hw => (O.valuation_le_one_iff _).1 hw.le
    have hsum : O.valuation (π • D i h + h • D i π) < 1 := by
      refine O.valuation.map_add_lt ?_ ?_
      · rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right'
          ((O.valuation_le_one_iff _).2 (w886360 i h (hmem h hh)))).trans_lt w237831
      · rw [smul_eq_mul, map_mul]
        exact (mul_le_of_le_one_right'
          ((O.valuation_le_one_iff _).2 (w886360 i π (hmem π w237831)))).trans_lt hh
    rw [← Derivation.leibniz, ← w355847, hD1, map_one] at hsum
    exact lt_irrefl _ hsum
  exact ⟨w333658, fun a => by rw [heq]; exact hπ.2 a⟩

theorem w630238 {ι : Type} [Finite ι] (C : ι → Prop) (f : ι → ℝ≥0∞)
    (h : 1 < ⨆ (j) (_ : C j), f j) : ∃ j, C j ∧ f j = ⨆ (j) (_ : C j), f j := by
  obtain ⟨w271445, -⟩ := lt_iSup_iff.1 h
  have : Nonempty ι := ⟨w271445⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ⨆ (_ : C j), f j)
  by_cases hc : C j
  · exact ⟨j, hc, by rw [← hj, iSup_pos hc]⟩
  · rw [← hj, iSup_neg hc] at h
    exact absurd h not_lt_bot

end w956429

theorem w263030 : w083057 := by
  intro hD L K _ _ _ _ X Δ n b q z ι D O hA hd hO hsub w886360
  obtain ⟨-, π, hπ, -⟩ := hD L K X O hO
  unfold w439130.w633140.v700469
  by_cases h1 : (⨆ (j) (_ : ∃ b, (∀ i, X.x i / X.x b ∈ O) ∧
      ∀ l, O.valuation (w399135 Δ b j l) < 1), (Δ.level : ENNReal) / Δ.weight j) ≤ 1
  · exact Or.inl (sup_eq_left.2 h1)
  obtain ⟨j, hC, w316654⟩ := w630238 _ _ (not_le.1 h1)
  obtain ⟨i, hi, hzi⟩ := w130467 Δ hA O hsub j hC
  exact Or.inr ⟨j, i, hi, w917300 hd O w886360 hπ i hzi,
    by rw [sup_eq_right.2 (not_le.1 h1).le, w316654]⟩

end w439130.w633140
