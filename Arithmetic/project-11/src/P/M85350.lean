import P.M95934
import P.M68901
import P.M93626
import P.M81874
import P.M28071

noncomputable section

namespace w403962.w487073.v801307

open NumberField Module
open w693281 (w153122 w200268 w447804)

theorem w661453 (F : Type) [Field F] [NumberField F] (d : ℕ) (hd : finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      w200268 F d θ f Δ co :=
  w447804 F d hd

theorem w738828 (d : ℕ) : ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 →
      ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ w439130.v896959.w168457 y ≤ w439130.v023688 m + C * w439130.v896959.w627752 F := by
  refine ⟨2 * d * w153122 d + d, fun F _ _ hd x m hm => ?_⟩
  obtain ⟨θ, _, Δ, co, hT⟩ := w661453 F d hd
  have hθ : w439130.v896959.w168457 θ ≤ w153122 d * w439130.v896959.w627752 F :=
      hT.w231143
  have w892405 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set z : 𝓞 F := ∑ a : Fin d, (co x a / (Δ * m)) • θ ^ (a : ℕ)
  refine ⟨x - m * z, ⟨z, by ring⟩, ?_⟩
  have key : (x - m * z) * Δ = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    simp_rw [Int.emod_def, sub_smul, Finset.sum_sub_distrib, ← hT.w026292 x]
    simp only [z, sub_mul, Finset.mul_sum, Finset.sum_mul, zsmul_eq_mul, Int.cast_mul]
    rw [mul_comm x]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
  have w220495 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      w439130.v896959.w168457 ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ w439130.v023688 Δ + w439130.v023688 m + d * w439130.v896959.w168457 θ := by
    intro a _
    have hr : w439130.v023688 (co x a % (Δ * m)) ≤ w439130.v023688 (Δ * m) := by
      refine w089074 ?_
      rw [abs_of_nonneg (by exact_mod_cast Int.emod_nonneg _ w892405)]
      exact_mod_cast (Int.emod_lt _ w892405).le
    have w462571 : (a : ℝ) * w439130.v896959.w168457 θ ≤ d * w439130.v896959.w168457 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (w779849 θ)
    linarith [w102211 (co x a % (Δ * m)) (θ ^ (a : ℕ)), w291279 Δ m,
      w403962.w525494.w200685 θ a]
  have hsum := w119883 _ _ (by positivity [w796135 Δ, w796135 m, w779849 θ]) w220495
  rw [← key, Finset.card_univ, Fintype.card_fin] at hsum
  have w157548 := w403962.w525494.w196034 (x - (m : 𝓞 F) * z) (Δ : 𝓞 F)
    (Int.cast_ne_zero.mpr hT.ne_zero)
  rw [hd, w403962.w525494.w337652] at w157548
  have hΔ : w439130.v023688 Δ ≤ w153122 d * w439130.v896959.w627752 F :=
      hT.w977616
  have hD : 1 ≤ w439130.v896959.w627752 F := w421693
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [w796135 Δ, mul_le_mul_of_nonneg_left hΔ w579870, mul_le_mul_of_nonneg_left hθ w579870]

end w403962.w487073.v801307
