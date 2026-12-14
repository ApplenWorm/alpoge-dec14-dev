module
public import P.M56830
import P.M55885
import P.M11041

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w353126
variable {R : w913560} {S : v232698 R} {k : ℕ} {x z : S.X} {u h w : S.v286093} {δ μ : ℕ × Nat.Primes → ℝ} {w344057 m : ℝ}

private theorem w250193 (hk : 0 < k) (hx : S.v035323 x u) (hz : S.v035323 z w)
    (w305471 : ∀ᶠ p in R.w113581, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.w113581 (𝓝 (k * w344057)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.w113581 (𝓝 m))
    (norm : ∀ᶠ p in R.w113581, w903466.w225675 (h p) ≤ k * w903466.w225675 (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.w113581, k * w903466.w225675 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ w903466.w530770 (h p) (w p)) :
    k * w225675 z ^ 2 - (m + ε) - k * w344057 * w225675 z ≤ w530770 x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ w344057 + √(2 * (m + ε) / k) := by
  have pos : ∀ᶠ p in R.w113581, (0 : ℝ) < S.lam p.1 :=
    ((w352097.w838450 S).comp R.w150986).eventually_gt_atTop 0
  have w851052 := hz.w795797
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  constructor
  ·
    have low := ((((w851052.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub (w851052.mul hδ))
    have key : ∀ᶠ p in R.w113581, (k : ℝ) * (w903466.w225675 (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
        w903466.w225675 (w p) / S.lam p.1 * (δ p / S.lam p.1) ≤ w903466.w530770 (u p) (w p) / (S.lam p.1 : ℝ) ^ 2 := by
      filter_upwards [pos, w305471, c2] with p hp hn hc
      have w994276 := w903466.w000746 (w p) (h p) (u p)
      rw [w903466.w044525 (w p), w903466.w044525 (w p), dist_comm] at w994276
      have w252856 := mul_le_mul_of_nonneg_left hn (w903466.w603083 (w p))
      have e : (k : ℝ) * (w903466.w225675 (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
          w903466.w225675 (w p) / S.lam p.1 * (δ p / S.lam p.1) =
          (k * w903466.w225675 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 - w903466.w225675 (w p) * δ p) / (S.lam p.1 : ℝ) ^ 2 := by
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have := le_of_tendsto_of_tendsto low (hx.w826453 hz) key
    linarith
  ·
    have inv : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
    have high := (hδ.const_mul (k : ℝ)⁻¹).add (((hμ.add_const ε).const_mul 2).div_const (k : ℝ)).sqrt
    rw [← mul_assoc, inv_mul_cancel₀ hk'.ne', one_mul] at high
    refine le_of_tendsto_of_tendsto ((hx.smul _).w844922 hz) high ?_
    filter_upwards [pos, w305471, c2, norm] with p hp hn hc hh
    have d1 : dist ((k : ℝ≥0)⁻¹ • u p) ((k : ℝ≥0)⁻¹ • h p) ≤ (k : ℝ)⁻¹ * δ p := by
      rw [w903466.v039638, inv]
      exact mul_le_mul_of_nonneg_left hn (inv_nonneg.2 hk'.le)
    have sq : dist ((k : ℝ≥0)⁻¹ • h p) (w p) ^ 2 ≤ 2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k := by
      rw [w903466.v758105, w903466.w889675, w903466.w126598, inv, le_div_iff₀ hk']
      have h0 := w903466.w603083 (h p)
      have hsq : w903466.w225675 (h p) ^ 2 ≤ (k * w903466.w225675 (w p)) ^ 2 := pow_le_pow_left₀ h0 hh 2
      have e : ((k : ℝ)⁻¹ * w903466.w225675 (h p)) ^ 2 * k = w903466.w225675 (h p) ^ 2 / k := by field_simp
      have e' : (k : ℝ)⁻¹ * w903466.w530770 (h p) (w p) * k = w903466.w530770 (h p) (w p) := by field_simp
      have : w903466.w225675 (h p) ^ 2 / k ≤ k * w903466.w225675 (w p) ^ 2 := by
        rw [div_le_iff₀ hk']
        nlinarith
      nlinarith
    have d2 := (le_abs_self _).trans (Real.abs_le_sqrt sq)
    have w881442 := (dist_triangle _ ((k : ℝ≥0)⁻¹ • h p) (w p)).trans (add_le_add d1 d2)
    have e : √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) / S.lam p.1 =
        √(2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k) := by
      rw [← Real.sqrt_sq hp.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hp.le]
      congr 1
      field_simp
    rw [← e, mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right w881442 hp.le

theorem v006164 (hk : 0 < k) (hx : S.v035323 x u) (hz : S.v035323 z w) (w305471 : ∀ᶠ p in R.w113581, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.w113581 (𝓝 (k * w344057)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.w113581 (𝓝 m))
    (norm : ∀ᶠ p in R.w113581, w903466.w225675 (h p) ≤ k * w903466.w225675 (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.w113581,
      k * w903466.w225675 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ w903466.w530770 (h p) (w p)) :
    k * w225675 z ^ 2 - m - k * w344057 * w225675 z ≤ w530770 x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ w344057 + √(2 * m / k) := by
  refine ⟨le_of_forall_pos_le_add fun ε hε => ?_, ?_⟩
  · have := (w250193 hk hx hz w305471 hδ hμ norm (c2 ε hε)).1
    linarith
  · have lim : Tendsto (fun ε : ℝ => w344057 + √(2 * (m + ε) / k)) (𝓝[>] 0) (𝓝 (w344057 + √(2 * m / k))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have c : Continuous fun ε : ℝ => w344057 + √(2 * (m + ε) / k) := by fun_prop
      simpa using c.tendsto 0
    exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε =>
      (w250193 hk hx hz w305471 hδ hμ norm (c2 ε hε)).2)

theorem w702817 (S : v232698 R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => v296260 R.n (S.w374330 p.1) a / (S.lam p.1 : ℝ) ^ 2) R.w113581 (𝓝 (v296260 R.n S.κ a)) := by
  have lim := S.w590038.comp R.w150986
  refine (tendsto_finsetSum _ fun j _ => lim.const_mul ((a j : ℝ) * ((j : ℕ) + 1))).congr fun p => ?_
  simp only [v296260, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end w357961.w075803.w353126
