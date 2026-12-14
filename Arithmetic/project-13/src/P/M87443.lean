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
  have w038678 : ∀ᶠ p in R.w113581, (0 : ℝ) < S.lam p.1 ∧
      k * w903466.w225675 (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * w903466.w225675 (w p) ≤ w903466.w530770 (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [w305471, norm, c2, R.w150986.eventually (w352097.w582702 S)] with p w305471 norm c2 one
    exact ⟨by linarith, w125725 hk norm rfl (by rwa [← sub_sub]) w305471⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.w795797.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.w795797)) (hx.w826453 hz) (w038678.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).w844922 hz) bound (w038678.mono fun p ⟨pos, _, w938749⟩ => ?_)
    refine (div_le_div_of_nonneg_right w938749 pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k =
        2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]

theorem v006164 (hk : 0 < k) (hx : S.v035323 x u) (hz : S.v035323 z w) (w305471 : ∀ᶠ p in R.w113581, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.w113581 (𝓝 (k * w344057)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.w113581 (𝓝 m))
    (norm : ∀ᶠ p in R.w113581, w903466.w225675 (h p) ≤ k * w903466.w225675 (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.w113581,
      k * w903466.w225675 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ w903466.w530770 (h p) (w p)) :
    k * w225675 z ^ 2 - m - k * w344057 * w225675 z ≤ w530770 x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ w344057 + √(2 * m / k) := by
  have all := fun ε hε => w250193 hk hx hz w305471 hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => w344057 + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (w344057 + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => w344057 + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)

theorem w702817 (S : v232698 R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => v296260 R.n (S.w374330 p.1) a / (S.lam p.1 : ℝ) ^ 2) R.w113581 (𝓝 (v296260 R.n S.κ a)) := by
  simp only [v296260, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.w590038.comp R.w150986).const_mul _

end w357961.w075803.w353126
