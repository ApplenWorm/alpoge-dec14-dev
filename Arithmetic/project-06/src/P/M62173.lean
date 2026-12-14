import P.M29261

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open NumberField

private theorem w291279 (a b : ℤ) : w439130.v023688 (a * b) ≤ w439130.v023688 a + w439130.v023688 b := by
  unfold w439130.v023688
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

private theorem w534530 {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) :
    w370835 (x * y) ≤ w370835 x + w370835 y := by
  unfold w370835
  rw [map_mul, ← add_div]
  gcongr
  exact w291279 _ _

private theorem w552212 {F : Type} [Field F] [NumberField F] {α : Type} [DecidableEq α] (t : Finset α)
    (f : α → 𝓞 F) : w370835 (∏ i ∈ t, f i) ≤ ∑ i ∈ t, w370835 (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [w370835, w439130.v023688]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (w534530 _ _).trans (add_le_add le_rfl ih)

private theorem w861672 (k : ℕ) : (w368313 k : ℝ) = 8 * (k : ℝ) ^ 2 := by
  simp [w368313]

theorem w942500 : w792571 := by
  intro F _ _ ι s k J z u g γ M U V m hk hsk w513829 hL w443195 hM w354958 hm
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w306636 : (0 : ℝ) < k := by linarith
  refine ⟨fun j hj => ?_, mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ => (hm j).1), ?_⟩
  · obtain ⟨hgk, hγ, w167722⟩ := w443195 j hj
    obtain ⟨-, w766263, w463900, -⟩ := hm ⟨j, hj⟩
    have w167635 : w751433 z U V (w903972 u s j) = U ⟨j, hj⟩ := by simp [w903972, hj, w751433]
    rw [w167635]
    refine ⟨?_, w766263, div_nonneg hγ zero_le_two, ?_⟩
    · unfold w368313
      nlinarith
    · have hg0 : (0 : ℝ) ≤ g j := Nat.cast_nonneg _
      have h1 : γ j + 1 / k ≤ g j * (w370835 (U ⟨j, hj⟩) / J) := by
        refine w167722.trans ?_
        gcongr
      have h2 : 1 / (8 * (k : ℝ) ^ 2) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : g j * (w370835 (U ⟨j, hj⟩) / (2 * J)) = g j * (w370835 (U ⟨j, hj⟩) / J) / 2 := by
        field_simp
      have h4 : 1 / (2 * (k : ℝ)) = 1 / k / 2 := by
        field_simp
      rw [w861672, h3]
      linarith
  · have hsum : ∑ j, w370835 (m j) ≤ J := by
      calc ∑ j, w370835 (m j) ≤ ∑ _j : Fin s, Real.log (9 * w281795 F ^ 2) :=
            Finset.sum_le_sum fun j _ => (hm j).2.2.2
        _ = s * Real.log (9 * w281795 F ^ 2) := by simp
        _ ≤ J := by
          by_cases w262360 : 0 ≤ Real.log (9 * w281795 F ^ 2)
          · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hsk) w262360).trans hL
          · have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
            nlinarith
    calc w370835 (M * ∏ j, m j) ≤ w370835 M + ∑ j, w370835 (m j) :=
          (w534530 _ _).trans (add_le_add le_rfl (w552212 _ _))
      _ ≤ k * J + J := add_le_add w354958 hsum
      _ ≤ (w368313 k : ℝ) * (2 * J) := by
        rw [w861672]
        nlinarith [mul_nonneg (sub_nonneg.2 w578897) w513829.le,
          mul_nonneg (mul_nonneg (sub_nonneg.2 w578897) (sub_nonneg.2 w578897)) w513829.le]

end w439130.w906888.w735106.v105787
