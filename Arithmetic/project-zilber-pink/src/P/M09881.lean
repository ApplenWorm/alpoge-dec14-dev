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
  S.v319415.w791263 _ z w641762.1 ▸ S.v319415.w581154 w641762.1 x x' (S.v319415.ν (P₀ R) z)

theorem w669117 (t : ℝ≥0) (x z : S.X) : S.w469344 (t • x) z = t * S.w469344 x z :=
  S.v319415.w110835 _ t x _ w641762.1

theorem w213975 {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  refine (zero_add β ▸ (w352097.w815415 S (.of_forall h)).add_const β).congr' ?_
  filter_upwards [w352097.w582702 S] with i hi
  field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']; ring

theorem w385108 (h : S.w668408 y) {ϱ : ℝ} (w041845 : 0 < ϱ) (word : ∀ i, S.A.v968609 (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) :
    S.w193074 T ∧ -(ϱ * S.v201174 T) ≤ S.ht y := by
  obtain ⟨C, hC⟩ := h.height.bound
  have ev := (w352097.w582702 S).and (w352097.w388164 R)
  have tm : S.w193074 T := ⟨word, C / ϱ, by
    filter_upwards [hC, ev] with i hi ⟨hl, w513829⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := (S.lam i : ℝ) ^ 2 * R.J i)
      (by positivity), neg_le, div_mul_eq_mul_div, le_div_iff₀ w041845] at *
    nlinarith [(le i).trans ((le_abs_self _).trans hi)]⟩
  refine ⟨tm, le_of_tendsto_of_tendsto (tm.w239244.const_mul ϱ).neg h.w809363.1 ?_⟩
  filter_upwards [ev] with i ⟨hl, w513829⟩
  rw [le_div_iff₀ (by positivity)]
  convert le i using 1; field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']

theorem w467098 {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0}
    (hm : S.v208099 (fun i => w783368 (a i) (k i) (y i)) w790841.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.w193074 fun i => (y i).step (j i)) :
    dist w790841 (ϱ • S.v510590 fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.v500975 fun i => (y i).step (a i)) -
        val (S.v500975 fun i => (y i).step (a i + k i))) := by
  have w573381 := ((S.w664113.w466224 fun i => (y i).step (a i)).sub
    (S.w664113.w466224 fun i => (y i).step (a i + k i : ℝ))).sqrt
  have lim := ((w213975 hk).mul w573381).add (w352097.w815415 S (c := 1)
    (.of_forall fun _ => abs_one.le))
  refine le_of_tendsto_of_tendsto (w535346 hm tm.w616572 ϱ) (by rwa [add_zero] at lim) ?_
  filter_upwards [w352097.w582702 S] with i hl
  have hb := w627817 (a i) (k i) (y i) (w352097.w136977 _) (j := j i)
    (by exact_mod_cast (hj i).1) (by rw [NNReal.coe_natCast]; exact_mod_cast (hj i).2)
    (ϱ * S.lam i)
  simp only [w934158, w560912.w859308 (w352097.w136977 _), w560912.w500733, smul_smul] at hb ⊢
  push_cast at hb ⊢; rw [div_mul_eq_mul_div, ← add_div]
  gcongr; linarith [hk i]

end w357961.w075803.w875043
