module

public import P.M28257

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field
open w357961 w903466 w904492

theorem w641940 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} (hM : M.v296260 = 1) {z : M.F} {R : ℕ}
    (h : w327685 z R) : w225675 z ≤ R := by
  have hsq := h.w803044
  set g : ℝ → ℝ := fun a => w322504.w553964 (z.step a) with hg
  have hanti : ∀ a b : ℝ, a ≤ b → g b ≤ g a := fun a b hab =>
    w322504.w367611.monotone (z.anti hab)
  have hS : ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * w322504.w553964 (z.step (R - i)) ≤ 0 := by
    have hrefl := Finset.sum_range_reflect
      (fun i : ℕ => (2 * (R - i : ℝ) - 1) * w322504.w553964 (z.step (R - i))) (2 * R)
    have h2 : 2 * ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * w322504.w553964 (z.step (R - i)) =
        ∑ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * w322504.w553964 (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * w322504.w553964 (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) := by
      rw [Finset.sum_add_distrib, hrefl]; ring
    have w220495 : ∀ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * w322504.w553964 (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * w322504.w553964 (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) ≤ 0 := by
      intro i hi
      have hi' : i < 2 * R := Finset.mem_range.1 hi
      have hc : (((2 * R - 1 - i : ℕ)) : ℝ) = 2 * R - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      have key : ∀ a b : ℝ, (a - b) * (g a - g b) ≤ 0 := by
        intro a b
        rcases le_total a b with hab | hab
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hanti a b hab])
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hanti b a hab])
      have := key (R - i) (R - (2 * R - 1 - i))
      simp only [hg] at this
      nlinarith [this]
    linarith [Finset.sum_nonpos w220495]
  rw [hM, mul_one] at hsq
  have h0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith [w603083 z, sq_nonneg (w225675 z - R), sq_nonneg (w225675 z + R)]

theorem w983429 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} (hM : M.v296260 = 1) {z : M.F} {R : ℕ}
    (h : w327685 z R) : w225675 z.w219048 ≤ R :=
  (w560912.w257955 (by rw [w322504.w948958]; exact hM) z).trans (w641940 hM h)

end w883580.Field
