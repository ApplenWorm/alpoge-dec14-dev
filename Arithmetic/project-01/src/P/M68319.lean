import Mathlib

noncomputable section

open MeasureTheory Metric Filter Topology MvPolynomial

namespace w675311.w008230

theorem w127987 {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : ∃ (B : ℝ) (d : ℕ), 1 ≤ B ∧ ∀ ξ : Fin n → ℂ, ‖eval ξ P‖ ≤ B * (1 + ∑ i, ‖ξ i‖ ^ 2) ^ d := by
  have N : ∀ ξ : Fin n → ℂ, 1 ≤ 1 + ∑ i, ‖ξ i‖ ^ 2 := fun ξ => le_add_of_nonneg_right (by positivity)
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨1 + ‖a‖, 0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨B, d, a, b⟩ := hp
    obtain ⟨B', d', a', b'⟩ := hq
    refine ⟨B + B', d + d', by linarith, fun ξ => ?_⟩
    rw [map_add, add_mul]
    exact norm_add_le_of_le ((b ξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (N ξ) (by omega)) (by linarith)))
      ((b' ξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (N ξ) (by omega)) (by linarith)))
  | mul_X p i hp =>
    obtain ⟨B, d, a, b⟩ := hp
    refine ⟨B, d + 1, a, fun ξ => ?_⟩
    have := Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    rw [map_mul, eval_X, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (b ξ) (by nlinarith [sq_nonneg (‖ξ i‖ - 1)]) (norm_nonneg _) (by positivity)

theorem v668546 {g x N K : ℝ} {u v : ℂ} {m k l : ℕ} (w586492 : 0 ≤ g) (x0 : 0 < x) (w314287 : 0 < N) (K0 : 0 < K) (h : ‖u‖ ^ 2 * x ^ m ≤ K * N ^ k) :
    g * ‖u * v‖ ^ 2 * Real.exp (-(Real.log K + (k + l : ℕ) * Real.log N)) ≤ g * ‖v‖ ^ 2 * Real.exp (-(m * Real.log x + l * Real.log N)) := by
  simp only [Real.exp_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log x0, Real.exp_log w314287, Real.exp_log K0, ← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity), norm_mul]
  exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left h (show 0 ≤ g * ‖v‖ ^ 2 * N ^ l by positivity)).trans_eq (by ring))

theorem bound {p x N B B' : ℝ} {D : ℂ} {c d : ℕ} (m : ℕ) (w966260 : 1 ≤ N) (w971503 : 1 ≤ B') (hD : ‖D‖ ≤ B' * N ^ d) (h : p * x * ‖D‖ ^ c ≤ B * N ^ c) :
    ‖D ^ (c * m)‖ ^ 2 * (max (p * x) 1) ^ m ≤ ((|B| + B' ^ c) * B' ^ c) ^ m * N ^ ((c + d * c + d * c) * m) := by
  have a : ‖D‖ ^ c ≤ B' ^ c * N ^ (d * c) := (pow_le_pow_left₀ (norm_nonneg _) hD c).trans_eq (by rw [mul_pow, pow_mul])
  have b : max (p * x) 1 * ‖D‖ ^ c ≤ (|B| + B' ^ c) * N ^ (c + d * c) := by
    rw [max_mul_of_nonneg _ _ (by positivity), one_mul]
    exact max_le (h.trans (mul_le_mul ((le_abs_self B).trans (le_add_of_nonneg_right (by positivity))) (pow_le_pow_right₀ w966260 (by omega)) (by positivity) (by positivity)))
      (a.trans (mul_le_mul (le_add_of_nonneg_left (abs_nonneg B)) (pow_le_pow_right₀ w966260 (by omega)) (by positivity) (by positivity)))
  have := pow_le_pow_left₀ (by positivity) (mul_le_mul b a (by positivity) (by positivity)) m
  refine le_of_eq_of_le ?_ (this.trans_eq ?_)
  · rw [norm_pow]
    ring
  · rw [pow_mul N _ m, ← mul_pow]
    congr 1
    ring

theorem bound' {x K : ℝ} {D π : ℂ} {m : ℕ} (m0 : m ≠ 0) (x0 : 0 ≤ x) (h : ‖D‖ ^ 2 * (max ((1 + ‖π‖ ^ 2) * x) 1) ^ m ≤ K) :
    ‖D‖ ^ 2 * (max x 1) ^ m ≤ K ∧ ‖D * π‖ ^ 2 * x ^ m ≤ K := by
  have p : 1 ≤ 1 + ‖π‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨le_trans ?_ h, le_trans ?_ h⟩
  · gcongr
    exact le_mul_of_one_le_left x0 p
  · rw [norm_mul, mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_left₀ (by positivity) (le_max_left _ _) m)) (sq_nonneg _)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ p m0)) (by positivity)

theorem w190033 {n : ℕ} {U : Set (Fin n → ℂ)} {W : (Fin n → ℂ) → ℝ} (hW : ∀ ξ ∈ U, 0 < W ξ) (f : (Fin n → ℂ) → ENNReal) {B : ENNReal}
    (h : ∀ ε > 0, ∫⁻ ξ in U ∩ W ⁻¹' Set.Ioi ε, f ξ ≤ B) : ∫⁻ ξ in U, f ξ ≤ B := by
  have e : U = ⋃ k : ℕ, U ∩ W ⁻¹' Set.Ioi (1 / (k + 1)) := Set.Subset.antisymm
    (fun ξ m => let ⟨k, hk⟩ := exists_nat_one_div_lt (hW ξ m); Set.mem_iUnion.2 ⟨k, m, hk⟩) (Set.iUnion_subset fun _ => Set.inter_subset_left)
  rw [e, setLIntegral_iUnion_of_directed]
  · exact iSup_le fun k => h _ (by positivity)
  · exact Monotone.directed_le fun a b w085426 => Set.inter_subset_inter_right U (Set.preimage_mono (Set.Ioi_subset_Ioi (Nat.one_div_le_one_div w085426)))

theorem w921442 {n : ℕ} {y : Fin n → ℂ} {f ψ W : (Fin n → ℂ) → ℝ} {B : NNReal} {C ρ : ℝ} (w873201 : 0 < ρ) (hf : ContinuousAt f y) (hψ : ContinuousAt ψ y) (w085608 : 0 < f y)
    (hW : ∀ᶠ ξ in 𝓝 y, W ξ ≤ C * ‖ξ - y‖)
    (h : ∀ s ≤ ρ, ∀ ε > 0, ∫⁻ ξ in ball y s, ENNReal.ofReal (f ξ * Real.exp (-((2 * n + 1 : ℕ) * Real.log (max (W ξ) ε) + ψ ξ))) ≤ B) : False := by
  obtain ⟨δ, δ0, hδ⟩ := exists_between (mul_pos w085608 (Real.exp_pos (-ψ y)))
  obtain ⟨r, w575353, hr⟩ := Metric.eventually_nhds_iff_ball.1 (hW.and ((hf.mul hψ.neg.rexp).eventually (lt_mem_nhds hδ)))
  obtain ⟨v, v0, w573381⟩ : ∃ v : ℝ, 0 < v ∧ volume (ball (0 : Fin n → ℂ) 1) = ENNReal.ofReal v :=
    ⟨_, ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  obtain ⟨K, K0, hK⟩ : ∃ K, 0 < K ∧ C ≤ K := ⟨|C| + 1, by positivity, by linarith [le_abs_self C]⟩
  obtain ⟨s, s0, hs⟩ := exists_between (lt_min (lt_min w873201 w575353) (show 0 < δ * v / (K ^ (2 * n + 1) * (B + 1)) by positivity))
  simp only [lt_min_iff] at hs
  have a := (setLIntegral_mono' (f := fun _ => ENNReal.ofReal (δ / (K * s) ^ (2 * n + 1))) measurableSet_ball fun ξ m => ENNReal.ofReal_le_ofReal ?_).trans
    (h s hs.1.1.le (K * s) (by positivity))
  · rw [setLIntegral_const, Measure.addHaar_ball_of_pos _ _ s0, w573381, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_coe, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at a
    have d : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by simp [Module.finrank_pi_fintype, mul_comm]
    have b := mul_lt_mul_of_pos_left ((lt_div_iff₀ (by positivity)).1 hs.2) (pow_pos s0 (2 * n))
    have c : 0 < (K * s) ^ (2 * n + 1) := by positivity
    rw [d] at a
    have e : s ^ (2 * n) * (s * (K ^ (2 * n + 1) * (B + 1))) = B * (K * s) ^ (2 * n + 1) + (K * s) ^ (2 * n + 1) := by ring
    linarith
  · obtain ⟨p, q⟩ := hr ξ (ball_subset_ball hs.1.2.le m)
    have w : W ξ ≤ K * s := p.trans (mul_le_mul hK (mem_ball_iff_norm.1 m).le (norm_nonneg _) K0.le)
    rw [max_eq_right w, neg_add, Real.exp_add, Real.exp_neg (_ * _), Real.exp_nat_mul, Real.exp_log (by positivity), mul_left_comm, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right q.le (by positivity)

end w675311.w008230
