module
public import P.M35896

@[expose] public section

noncomputable section
namespace w439130.w979832.w483981

namespace w815862

variable {d : ℕ}

theorem w172561 (x : Fin d → ℤ) : 0 ≤ w013086 x :=
  Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd (s := Finset.univ) (f := x))

theorem w756063 (x : Fin d → ℤ) (i : Fin d) : w013086 x ∣ x i :=
  Finset.gcd_dvd (Finset.mem_univ i)

theorem w481936 (x : Fin d → ℤ) : w013086 x = 0 ↔ x = 0 := by
  unfold w013086
  rw [Finset.gcd_eq_zero_iff, funext_iff]
  simp

theorem w542724 (x : Fin d → ℤ) : x = w013086 x • w008284 x := by
  funext i
  simp only [w008284, Pi.smul_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' (w756063 x i)).symm

theorem w924046 {x : Fin d → ℤ} (hx : x ≠ 0) : w013086 (w008284 x) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
  exact Finset.gcd_div_eq_one (Finset.mem_univ i) hi

theorem w033887 (x : Fin d → ℤ) : w013086 (-x) = w013086 x := by
  apply Int.dvd_antisymm (w172561 _) (w172561 _)
  · exact Finset.dvd_gcd fun i _ => by simpa using w756063 (-x) i
  · exact Finset.dvd_gcd fun i _ => by simpa using (w756063 x i).neg_right

theorem w064877 (x : Fin d → ℤ) : w008284 (-x) = -w008284 x := by
  funext i
  simp only [w008284, w033887, Pi.neg_apply]
  exact Int.neg_ediv_of_dvd (w756063 x i)

theorem v755945 (x y : Fin d → ℤ) : x ⬝ᵥ y = w013086 x * (w008284 x ⬝ᵥ y) := by
  conv_lhs => rw [w542724 x]
  rw [smul_dotProduct, smul_eq_mul]

theorem w743650 (x : Fin d → ℤ) : 0 ≤ w248526 x := by
  unfold w248526 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem w582212 (x : Fin d → ℤ) : w248526 x = w013086 x ^ 2 * w248526 (w008284 x) := by
  unfold w248526
  conv_lhs => rw [w542724 x]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

end w815862

open w815862 in
theorem w176494 : w815862 := by
  intro d x y
  refine ⟨w172561 x, w756063 x, fun hx => ⟨?_, w924046 hx⟩,
    w542724 x, ?_, ?_, ?_⟩
  · exact lt_of_le_of_ne (w172561 x) fun h => hx ((w481936 x).1 h.symm)
  · rw [w064877]
    simp [w248526]
  · rw [v755945, mul_eq_zero, w481936, or_comm]
  · rcases eq_or_ne x 0 with hx | hx
    · have h0 : w008284 x = 0 := by
        funext i
        simp [w008284, hx]
      rw [h0, hx]
    · have hg : 1 ≤ w013086 x := lt_of_le_of_ne (w172561 x)
        (fun h => hx ((w481936 x).1 h.symm))
      rw [w582212 x]
      have hp := w743650 (w008284 x)
      have : 1 ≤ w013086 x ^ 2 := one_le_pow₀ hg
      nlinarith

end w439130.w979832.w483981
