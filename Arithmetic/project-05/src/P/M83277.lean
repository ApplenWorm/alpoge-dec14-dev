import P.M99866

noncomputable section
namespace w439130.w000119
open NumberField Module w439130.v896959

namespace w134635

theorem w316282 (F : Type) [Field F] [NumberField F] : 0 ≤ w627752 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold w627752
  linarith

theorem w531923 {ι : Type} [Fintype ι] (m u : ι → ℝ) (hm : ∀ v, 1 ≤ m v) (hu : ∀ v, 0 ≤ u v) (w : ι) :
    u w ≤ ∑ v, m v * u v := by
  calc u w ≤ m w * u w := le_mul_of_one_le_left (hu w) (hm w)
    _ ≤ ∑ v, m v * u v :=
      Finset.single_le_sum (f := fun v => m v * u v)
        (fun v _ => mul_nonneg (le_trans zero_le_one (hm v)) (hu v)) (Finset.mem_univ w)

end w134635

open w134635 in
theorem w865815 : w134635 := by
  intro hP F _ _ x y hy w974735 w
  set h := w351061.ht ((x : F) / y)
  set t : InfinitePlace F → ℝ := fun v => Real.log (max (v (x : F)) (v (y : F))) with ht
  have hsum := hP F x y hy
  have hN : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) := Real.log_natCast_nonneg _
  have w098827 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have w799057 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + w627752 F - t v) ≤ finrank ℚ F * w627752 F := by
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + w627752 F - t v) =
        (∑ v : InfinitePlace F, (v.mult : ℝ)) * (h + w627752 F) - ∑ v : InfinitePlace F, (v.mult : ℝ) * t v := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, w098827]
    simp only [ht]
    linarith
  have hw := w531923 (fun v : InfinitePlace F => (v.mult : ℝ)) (fun v => h + w627752 F - t v)
    (fun v => InfinitePlace.one_le_mult) (fun v => by simp only [ht]; linarith [w974735 v]) w
  have hL := w316282 F
  simp only [ht] at hw
  linarith

end w439130.w000119
