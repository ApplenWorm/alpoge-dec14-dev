import P.M36852
import P.M57140
import P.M58385

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w703055

variable {T : Finset ℂ} {u : ℂ → ℝ}

private theorem w187050 {k : ℕ} {f : Fin k → ℂ → ℂ} {s : ℂ} (hf : ∀ i, AnalyticAt ℂ (f i) s) :
    ContinuousAt (v728589 f) s :=
  tendsto_finsetSum Finset.univ fun i _ => ((hf i).continuousAt.norm).tendsto.pow 2

private theorem w810280 {N : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖w913405 T N z‖ ^ 2 ≤ (∏ t ∈ T, (1 + ‖t‖)) ^ 2 := by
  rw [w913405, norm_div, norm_pow, hz, one_pow, div_one, norm_prod]
  gcongr with t ht
  exact (norm_sub_le _ _).trans (by rw [hz])

private theorem w662550 {m : ℕ} {b C : ℝ} (hT : ∀ s ∈ T, 1 < ‖s‖)
    (hloc : ∀ s ∉ T, ∃ (k : ℕ) (f : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (f i) s) ∧ ∀ᶠ z in 𝓝 s, u z = v728589 f z)
    (hnn : ∀ s ∉ T, 0 ≤ u s) (hC : ∀ s ∉ T, u s ≤ C * (1 + ‖s‖ ^ 2) ^ m) (w055743 : 0 ≤ b)
    (hb : ∀ s, ‖s‖ = 1 → u s ≤ b) (k : ℕ) {s : ℂ} (hs : 1 ≤ ‖s‖) :
    u s ^ k * ‖w913405 T (m * k) s‖ ^ 2 ≤ b ^ k * (∏ t ∈ T, (1 + ‖t‖)) ^ 2 := by
  have hcont : ∀ z ∉ T, ContinuousAt (fun z => u z ^ k) z := fun z hz => by
    obtain ⟨r, f, hf, he⟩ := hloc z hz
    exact ((w187050 hf).congr (he.mono fun _ h => h.symm)).pow k
  have w700477 : ∀ z ∉ T, |u z ^ k| ≤ C ^ k * (1 + ‖z‖ ^ 2) ^ (m * k) := fun z hz => by
    rw [abs_of_nonneg (pow_nonneg (hnn z hz) k), pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (hnn z hz) (hC z hz) k
  refine w478170 (v := fun z => u z ^ k * ‖w913405 T (m * k) z‖ ^ 2) (by positivity)
    (w145846 hcont w700477) (w964180 w700477) ?_ ?_ hs
  · intro z hz hpos hmax
    have w650175 : z ∉ T := fun h => by
      simp [w913405, Finset.prod_eq_zero h (sub_self z)] at hpos
    obtain ⟨r, f, hf, he⟩ := hloc z w650175
    have w333658 : z ≠ 0 := fun h => by
      rw [h, norm_zero] at hz
      exact absurd hz (by norm_num)
    exact w879407 (k := k) hf (w089229 w333658) (he.mono fun y hy => by rw [hy]) hpos hmax
  · intro z hz
    have w650175 : z ∉ T := fun h => (hT z h).ne' hz
    exact mul_le_mul (pow_le_pow_left₀ (hnn z w650175) (hb z hz) k) (w810280 hz) (by positivity)
      (by positivity)

end w703055

open w703055 in
theorem w656674 : w060937 := by
  intro T u m b C hT hloc hC hb s hs h1
  have hnn : ∀ z ∉ T, 0 ≤ u z := fun z hz => by
    obtain ⟨r, f, -, he⟩ := hloc z hz
    rw [he.self_of_nhds]
    exact w584610 _
  have w055743 : 0 ≤ b := (hnn 1 fun h => by simpa using hT 1 h).trans (hb 1 norm_one)
  have hP : 0 < ‖∏ t ∈ T, (s - t)‖ :=
    norm_pos_iff.2 (Finset.prod_ne_zero_iff.2 fun t ht => sub_ne_zero.2 fun h => hs (h ▸ ht))
  have hs0 : 0 < ‖s‖ := one_pos.trans_le h1
  refine w376137 (K := (∏ t ∈ T, (1 + ‖t‖)) ^ 2 * (‖s‖ ^ (T.card + 1)) ^ 2 / ‖∏ t ∈ T, (s - t)‖ ^ 2)
    (by positivity) fun k => ?_
  have h := w662550 hT hloc hnn hC w055743 hb k h1
  rw [w913405, norm_div, norm_pow, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine h.trans_eq ?_
  ring

end w439130.w705092.v776857
