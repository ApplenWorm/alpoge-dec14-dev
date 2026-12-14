module

public import Mathlib

@[expose] public section

open Finset Filter Topology
namespace w357961.v174784.w647763

theorem w193392 {a C D : ℝ}
    (h : ∀ k : ℕ, 1 ≤ k → k * a ≤ C + D * Real.log k) : a ≤ 0 := by
  have hl := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul D |>.add (tendsto_const_div_atTop_nhds_zero_nat C)
  refine ge_of_tendsto (by simpa using hl) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [mul_div_assoc', ← add_div, le_div_iff₀ hk']
  linarith [h k hk]

theorem w432564 {𝔲 h : ℝ → ℝ} (w414011 : Continuous 𝔲) (hh : Continuous h)
    (step : ∀ η r, 0 < η → η ≤ r → r + η ≤ 1 → h r - h (r - η) ≤ 𝔲 (r + η) - 𝔲 r) :
    h 1 - h 0 ≤ 𝔲 1 - 𝔲 0 := by
  have key (n : ℕ) : h (n * (1 / (n + 1))) - h 0 ≤ 𝔲 1 - 𝔲 (1 / (n + 1)) := by
    set η : ℝ := 1 / (n + 1)
    have hη : 0 < η := by positivity
    have hn : ((n : ℝ) + 1) * η = 1 := mul_one_div_cancel (by positivity)
    have hs := sum_le_sum fun k (hk : k ∈ range n) => by
      have : (k : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hk
      exact step η ((k + 1) * η) hη (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]) (by nlinarith)
    have e1 := sum_range_sub (fun k : ℕ => h (k * η)) n
    have e2 := sum_range_sub (fun k : ℕ => 𝔲 ((k + 1) * η)) n
    push_cast at e1 e2
    have r1 (k : ℝ) : (k + 1) * η - η = k * η := by ring
    have r2 (k : ℝ) : (k + 1) * η + η = (k + 1 + 1) * η := by ring
    simp only [r1, r2, e1, e2] at hs
    simpa [hn] using hs
  have hη : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (1 / (n + 1))) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hη
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    field_simp
    ring
  have h2 : Tendsto (fun n : ℕ => 𝔲 1 - 𝔲 (1 / (n + 1))) atTop (𝓝 (𝔲 1 - 𝔲 0)) :=
    tendsto_const_nhds.sub ((w414011.tendsto 0).comp hη)
  exact le_of_tendsto_of_tendsto' (((hh.tendsto 1).comp h1).sub_const _) h2 key

end w357961.v174784.w647763
