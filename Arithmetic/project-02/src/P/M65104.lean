import P.M68002
import P.M38690
import P.M87951

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

theorem w053342 : w192534 := by
  intro w292208 sh w938749 w041592 n X _ U ι _ B hU hB
  obtain ⟨a, ha, w624315⟩ := w899333.w970816 w041592 hU hB
  refine ⟨a * n, (U.Δ.totalDegree + 1) * (a * n * 2), fun φ hφ f hf => ?_⟩
  obtain ⟨c, hc, M, hM⟩ := w624315 φ hφ
  obtain ⟨c₀, hc₀, _, -, w328243⟩ := w322457 w938749 U.Δ
  obtain ⟨K, hK, w462571⟩ := w571811 U.Δ ha
  obtain ⟨C, -, hC⟩ := w899333.w658243 w292208 hf M
  have hK₀ : 0 < K := one_pos.trans_le hK
  have hb : 0 < min c (c₀ / K) := lt_min hc (div_pos hc₀ hK₀)
  refine ⟨w772980 (w947094 (w690205 _) _) hf.1, fun x hx => by simp [hf.2.1 x hx],
    C / min c (c₀ / K) ^ (2 * n), fun x hx => ?_⟩
  have hρ := (w206379 U.Δ (U.p x)).2 (hU.2.1 x hx)
  have hr : 0 < min c (c₀ / K) * v455516 U.Δ (U.p x) ^ a := mul_pos hb (pow_pos hρ a)
  have hle : min c (c₀ / K) * v455516 U.Δ (U.p x) ^ a ≤ c₀ * v455516 U.Δ (U.p x) :=
    calc _ ≤ c₀ / K * (K * v455516 U.Δ (U.p x) ^ 1) :=
          mul_le_mul (min_le_right _ _) (w462571 _) (pow_pos hρ a).le (div_pos hc₀ hK₀).le
      _ = _ := by field_simp
  obtain ⟨σ, hσ, e⟩ := w862612 sh hU isOpen_ball (convex_ball _ _)
    (fun ζ hζ => (w328243 _ ζ (ball_subset_ball hle hζ)).1) hx (mem_ball_self hr)
  have h := hC _ _ σ hr hσ fun ζ hζ => by
    have := hM _ _ σ hσ (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hρ a).le) ζ hζ
    linarith [(abs_le.1 this).2]
  rw [e] at h
  have hw := pow_pos (w754003 (U.p x)) ((U.Δ.totalDegree + 1) * (a * n * 2))
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add, w313124, norm_mul, norm_pow,
    w099098, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb _), ← mul_assoc]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h hw.le)
  generalize 1 + w142498 (U.p x) = w
  ring

end w439130.w705092.v776857
