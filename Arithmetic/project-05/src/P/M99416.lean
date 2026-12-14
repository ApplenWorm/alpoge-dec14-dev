module
public import P.M48077

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.v631890
open w439130.V.v801307 NumberField Module w351061
open w439130.v896959 (w168457 w627752)

namespace w816804

theorem w819878 {F ζ : Type} [Field F] [NumberField F] [Fintype ζ] (z : ζ → F) (H : ℝ)
    (hz : ∀ i, ht (z i) ≤ H) : ∑ i, ht (z i) ≤ (Fintype.card ζ : ℝ) * H := by
  calc ∑ i, ht (z i) ≤ ∑ _i : ζ, H := Finset.sum_le_sum fun i _ => hz i
    _ = (Fintype.card ζ : ℝ) * H := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end w816804

theorem w980274 : w816804 := by
  intro w392772 ideal d ζ _
  refine ⟨(d : ℝ) ^ 2 * Fintype.card ζ, ?_⟩
  intro F _ _ hd z H _ hz t w785228
  obtain ⟨I, hI, hden, hnorm, -⟩ := ideal F ζ z
  have hle : Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w := by
    calc Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) := hnorm
      _ ≤ (finrank ℚ F : ℝ) ^ 2 * ((Fintype.card ζ : ℝ) * H) :=
        mul_le_mul_of_nonneg_left (w816804.w819878 z H hz) (by positivity)
      _ = (d : ℝ) ^ 2 * Fintype.card ζ * H := by rw [hd]; ring
      _ ≤ _ := w785228
  obtain ⟨u, hu, hu0, hsize⟩ := w392772 F I hI t hle
  refine ⟨u, hu0, hden u hu, fun v => ?_⟩
  have h := hsize v
  rwa [hd] at h

end w439130.v262029.w487073.v631890
