module

public import P.M33434
import P.M11882
import P.M11041
import P.M64188

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w075803.w875043
open w903466 w560912 v232698
variable {R : w913560} {S : v232698 R} {x w790841 z : S.X} {y : ℕ → S.A.M.F} {T : S.w599178}

theorem w135630 (x x' z : S.X) : S.w469344 x z - S.w469344 x' z ≤ dist x x' * w075803.w225675 z :=
  (S.v319415.w581154 w641762.1 x x' _).trans_eq (congrArg _ (S.v319415.w791263 _ z w641762.1))

theorem w669117 (t : ℝ≥0) (x z : S.X) : S.w469344 (t • x) z = t * S.w469344 x z := S.v319415.w110835 _ t x _ w641762.1

theorem w213975 {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  have lim := (w352097.w815415 S (.of_forall h)).add_const β
  rw [zero_add] at lim
  refine lim.congr' (S.w582702.mono fun i hi => ?_)
  field_simp
  ring

theorem w385108 (h : S.w668408 y) {ϱ : ℝ} (w041845 : 0 < ϱ) (word : ∀ i, S.A.v968609 (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) : S.w193074 T ∧ -(ϱ * S.v201174 T) ≤ S.ht y := by
  have quot : ∀ᶠ i in (R.U : Filter ℕ), 0 < S.lam i * R.J i ∧ -(ϱ * (S.d.deg (T i) / (S.lam i * R.J i))) ≤
      S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [S.w582702, w352097.w388164 R] with i h₁ h₂
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le i) (by positivity))⟩
    field_simp
  have tm : S.w193074 T := by
    refine ⟨word, (S.ht y + 1) / ϱ, ?_⟩
    filter_upwards [quot, (w668408.w809363 h).1.eventually_le_const (lt_add_one _)] with i ⟨pos, hi⟩ bound
    rw [← neg_mul, ← le_div_iff₀ pos, neg_le, le_div_iff₀ w041845]
    linarith
  exact ⟨tm, le_of_tendsto_of_tendsto (tm.w239244.const_mul ϱ).neg (w668408.w809363 h).1
    (quot.mono fun _ => And.right)⟩

theorem w467098 {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0} (hm : S.v208099 (fun i => w783368 (a i) (k i) (y i)) w790841.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.w193074 fun i => (y i).step (j i)) :
    dist w790841 (ϱ • S.v510590 fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.v500975 fun i => (y i).step (a i)) - val (S.v500975 fun i => (y i).step (a i + k i))) := by
  have bound := ((w213975 hk).mul ((S.w664113.w466224 fun i => (y i).step (a i)).sub
    (S.w664113.w466224 fun i => (y i).step (a i + k i))).sqrt).add
    (w352097.w815415 S (f := fun _ => 1) (c := 1) (.of_forall fun _ => by simp))
  rw [add_zero] at bound
  refine le_of_tendsto_of_tendsto' (w535346 hm tm.w616572 ϱ) bound fun i => ?_
  rw [w934158, w859308 (w352097.w136977 S.A), ← w500733, ← mul_smul, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ((w627817 _ _ _ (w352097.w136977 S.A) ?_ ?_ _).trans
    (add_le_add le_rfl (hk i))) (Nat.cast_nonneg _)
  · exact_mod_cast (hj i).1
  · rw [NNReal.coe_natCast]
    exact_mod_cast (hj i).2

end w357961.w075803.w875043
