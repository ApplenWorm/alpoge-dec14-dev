import P.M70313
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w585097 : w986129 := by
  intro hF hX hS L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc μ δ T hμ hδ δ0 w744651 hlt
  have := hx.closed
  obtain ⟨w511031, -, w279730, -, -⟩ := hF L Ω K t x ht hx B hB
  rcases isEmpty_or_nonempty σ with h | h
  · simp at hlt
  have HH : 0 ≤ B (v510590 K ({1, x} : Finset K)) (v510590 K ({1, x} : Finset K)) := w613959 hB (w556082 x) (w583926 (w556082 x))
  set Z := δ • v510590 K ({1, x} : Finset K) - T • v892529 K t with w512847
  obtain ⟨C, hC⟩ := hS L Ω K t x ht hx B hB W σ o G e M hc h (Z - μ)
  have w240417 : (fun i => M i + (Z - μ)) = fun i => M i - μ + Z := funext fun i => by abel
  rw [w240417] at hC
  have w118882 : B (v892529 K t) Z = δ := by simp [w512847, w511031, w279730, Rat.smul_def]
  have w091238 : -(2 * δ * T) ≤ B Z Z := by
    have : B Z Z = δ ^ 2 * B (v510590 K ({1, x} : Finset K)) (v510590 K ({1, x} : Finset K)) - 2 * δ * T := by
      simp only [w512847, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def, w511031, w279730,
        hB.symm _ (v892529 K t)]
      ring
    nlinarith [mul_nonneg (sq_nonneg (δ : ℝ)) HH]
  have w279962 : ∑ i, (M i - μ) = 0 := by simp [hμ, Nat.cast_smul_eq_nsmul]
  have w873201 : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set ρ := (Fintype.card σ : ℝ) with hρ
  set S := ∑ i, B (M i - μ) (M i - μ) with hS'
  have s1 : ∑ i, B (M i - μ + Z) (M i - μ + Z) = S + ρ * B Z Z := by
    have : ∑ i, B Z (M i - μ) = 0 := by rw [← map_sum, w279962, map_zero]
    simp only [map_add, LinearMap.add_apply, hB.symm _ Z, Finset.sum_add_distrib, this, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have s2 : ∑ i, ∑ j, B (M i - μ + Z) (M j - μ + Z) = ρ ^ 2 * B Z Z := by
    have : ∑ i, (M i - μ + Z) = Fintype.card σ • Z := by simp [Finset.sum_add_distrib, w279962, -Finset.sum_sub_distrib]
    simp only [← map_sum]
    rw [← LinearMap.map_sum₂, this]
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    ring
  have S0 : 0 < S := lt_of_le_of_lt (by positivity) hlt
  have w269957 : 0 < S + ρ * (ρ + 1) * B Z Z := by nlinarith [mul_le_mul_of_nonneg_left w091238 (by positivity : 0 ≤ ρ * (ρ + 1))]
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_min_image (fun i => B (v892529 K t) (M i - μ) + δ) Finset.univ_nonempty
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (max (C / (B (v892529 K t) (M i₀ - μ) + δ))
    (2 * |C| * (ρ * (ρ + 1)) / (S + ρ * (ρ + 1) * B Z Z))))
  simp only [max_lt_iff, div_lt_iff₀ w269957, div_lt_iff₀ (hδ i₀)] at hm
  obtain ⟨m1, w066881, w894543⟩ := hm
  have hI : ∀ α : σ →₀ ℕ, α ∈ Finset.univ.finsuppAntidiag m ↔ ∑ i, α i = m := fun α => by
    simp [Finset.mem_finsuppAntidiag]
  refine ⟨m, by exact_mod_cast zero_lt_one.trans m1, hC m _ (fun α hα => ⟨(hI α).1 hα, fun β hβ _ => (hI β).2 hβ⟩)
    (fun α hα => w066881.le.trans ?_) ?_⟩
  · rw [← (hI α).1 hα, Nat.cast_sum, Finset.sum_mul, mono, map_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, map_add, w118882, Rat.smul_def, Rat.cast_natCast]
    exact mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) (Nat.cast_nonneg _)
  have w747341 : ∀ α : σ →₀ ℕ, B (mono (fun i => M i - μ + Z) α) (mono (fun i => M i - μ + Z) α) =
      ∑ i, ∑ j, α i * α j * B (M i - μ + Z) (M j - μ + Z) := fun α => by
    simp only [mono, LinearMap.map_sum₂, map_sum (B _), map_smul, LinearMap.smul_apply, Rat.smul_def, Rat.cast_natCast,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hB.symm]
  have key := hX σ m _ hI (fun i j => B (M i - μ + Z) (M j - μ + Z)) ρ rfl
  have c0 : (0 : ℝ) < (Finset.univ.finsuppAntidiag m : Finset (σ →₀ ℕ)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨Finsupp.single i₀ m, (hI _).2 (by simp)⟩
  rw [Finset.sum_congr rfl fun α _ => w747341 α]
  refine lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ ρ * (ρ + 1))
  rw [key, s1, s2, ← mul_assoc, mul_comm]
  refine mul_lt_mul_of_pos_left ?_ c0
  have a1 : C * (m + 1) ≤ 2 * |C| * m := by nlinarith [le_abs_self C, abs_nonneg C]
  have a2 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ ρ * (ρ + 1))
  have a3 := mul_lt_mul_of_pos_left w894543 (zero_lt_one.trans m1)
  have w560602 : 0 ≤ m * ρ * S := by positivity
  nlinarith

end w439130.w893729.w657597
