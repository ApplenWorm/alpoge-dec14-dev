module
public import P.M14356
public import P.M43692

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w268495.w147311
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : w541013 L}

theorem w954945 (x : (L ≃ₐ[ℚ] L) × ℕ) : E.w889942 (E.w889942 x) = E.w889942 x := by
  have hm : 0 < E.m₁ := E.w132638
  have hq : (E.w646443 - 1 - (E.w889942 x).2) / E.m₁ = 0 := by
    show (E.w646443 - 1 - (x.2 + (E.w646443 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.w646443 - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.w889942 (E.w889942 x) = (E.w196953⁻¹ ^ ((E.w646443 - 1 - (E.w889942 x).2) / E.m₁) * (E.w889942 x).1,
    (E.w889942 x).2 + (E.w646443 - 1 - (E.w889942 x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem w114562 (F : E.w958371) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.w807316 F.σ F.r F.V τ j k ≤ 1 := by
  unfold w541013.w807316
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.w364546 k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem w624659 (F : E.w958371) : ∀ τ k μ, F.y τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [w958371.y, w958371.s, w541013.v500975, Pi.add_apply]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    omega
  · exact zero_le
  · exact le_rfl

theorem w754420 (F : E.w958371) : ∀ τ k μ, F.w456816 τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [w958371.w456816, w958371.s, w541013.w740982, w541013.v500975]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : (τ, j) = F.V ∧ k < F.r
  · have w370123 := hc.2
    have hV : w637528 F.V.1 F.V.2 F.r τ j = F.r := by
      unfold w637528
      rw [if_pos ⟨congrArg Prod.fst hc.1, congrArg Prod.snd hc.1⟩]
    have h1 := w114562 F τ j k
    split_ifs with hk
    · calc E.w807316 F.σ F.r F.V τ j k * (E.w317654 j).indicator 1 μ
          ≤ 1 * (E.w317654 j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 (zero_le)
        _ = _ := one_mul _
    · exfalso
      apply hk
      simp only [Pi.add_apply, hV]
      omega
  · have h0 : E.w807316 F.σ F.r F.V τ j k = 0 := by
      unfold w541013.w807316
      rw [if_neg hc]
    rw [h0, zero_mul]
    exact zero_le

theorem w733527 (F : E.w958371) : F.v116123 = F.w456816 + F.c := by
  funext τ k μ
  simp only [w958371.v116123, w958371.w456816, w958371.c, w541013.w740982, Pi.add_apply,
    ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  by_cases h : (τ, j) = F.V
  · have hj' := Finset.mem_range.mp hj
    have hV : E.w889942 (τ, j) = (τ, j) := by
      rw [h]
      exact w954945 (F.τ, F.i)
    rw [if_pos h, add_zero, w777362.w528179.w332230]
    simp only [w541013.w807316]
    by_cases hk : k < F.r
    · rw [if_pos ⟨hj', hV, hk⟩, if_pos ⟨h, hk⟩]
    · rw [if_neg (fun hc => hk hc.2.2), if_neg (fun hc => hk hc.2)]
  · have h0 : E.w807316 F.σ F.r F.V τ j k = 0 := by
      simp only [w541013.w807316]
      rw [if_neg (fun hc => h hc.1)]
    rw [if_neg h, h0, zero_add]

theorem order (F : E.w958371) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.w456816 τ j μ ≤ F.s τ j μ) ∧ F.v116123 = F.w456816 + F.c :=
  ⟨w624659 F, w754420 F, w733527 F⟩

end w920300.w541013.w268495.w147311

end
