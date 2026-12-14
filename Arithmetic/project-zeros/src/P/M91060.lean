import Mathlib
import P.M33870
import P.M00242
import P.M91309
import P.M09348

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem w533441 (α : K) (hα : α ≠ 0) (J : (Ideal (𝓞 K))⁰) (s : ℂ) :
    w801888 ((FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
        (fun _ ↦ 1) s =
      ((|Algebra.norm ℚ α| : ℝ) : ℂ) ^ (-s) *
        w801888 (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K) (fun _ ↦ 1) s := by
  classical
  have w092446 : IsAlgebraic ℤ α :=
    IsFractionRing.isAlgebraic_iff ℤ ℚ K |>.mpr (.of_finite ℚ α)
  obtain ⟨d, β, hd, w787461⟩ := w092446.exists_nsmul_eq (𝓞 K)
  have w413635 : (β : K) = (d : K) * α := by
    rw [← nsmul_eq_mul, w787461]
  have hβ : β ≠ 0 := by
    intro h
    have : (β : K) = 0 := by rw [h]; rfl
    rw [w413635] at this
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hd (by exact_mod_cast h1)
    · exact hα h1
  have w181343 : (fun x ↦ (d : K) * x) ''
      ((FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) : Set K) =
      (((Ideal.span {β} * (J : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) : Set K) := by
    rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton]
    ext x
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨j, hj, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hz
      refine FractionalIdeal.mem_singleton_mul.mpr ⟨j, hj, ?_⟩
      show (d : K) * (α * j) = (β : K) * j
      rw [w413635]; ring
    · intro hx
      obtain ⟨j, hj, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp hx
      refine ⟨α * j, FractionalIdeal.mem_singleton_mul.mpr ⟨j, hj, rfl⟩, ?_⟩
      show (d : K) * (α * j) = (β : K) * j
      rw [w413635]; ring
  have h1 := w543271
    ((FractionalIdeal.spanSingleton (𝓞 K)⁰ α *
        ((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
    (fun _ ↦ (1 : ℂ)) hd s
  have h2 := w008658 β hβ J (fun _ ↦ (1 : ℂ)) (fun _ _ ↦ rfl) s
  rw [w181343, h2] at h1
  have hnorm : Algebra.norm ℚ (β : K) = (d : ℚ) ^ Module.finrank ℚ K * Algebra.norm ℚ α := by
    rw [w413635, map_mul]
    congr 1
    rw [show (d : K) = algebraMap ℚ K (d : ℚ) by simp, Algebra.norm_algebraMap]
  have hcp : ((|Algebra.norm ℚ (β : K)| : ℝ) : ℂ) ^ (-s) =
      ((d : ℂ) ^ Module.finrank ℚ K) ^ (-s) * ((|Algebra.norm ℚ α| : ℝ) : ℂ) ^ (-s) := by
    have e : ((|Algebra.norm ℚ (β : K)| : ℝ) : ℂ) =
        (((d : ℝ) ^ Module.finrank ℚ K : ℝ) : ℂ) * ((|Algebra.norm ℚ α| : ℝ) : ℂ) := by
      rw [hnorm]
      push_cast
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ Module.finrank ℚ K)]
      push_cast
      ring
    rw [e, mul_cpow_ofReal_nonneg (by positivity) (abs_nonneg _)]
    push_cast
    rfl
  rw [hcp, mul_assoc] at h1
  have w713276 : ((d : ℂ) ^ Module.finrank ℚ K) ^ (-s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro h
    exact hd (by exact_mod_cast pow_eq_zero_iff'.mp h.1 |>.1)
  exact (mul_left_cancel₀ w713276 h1).symm

end w838313

end v648205
