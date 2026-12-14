module

public import P.M67106
public import P.M21999
import P.M77897

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w331419
open w903466 w081155 w322504
universe u

section w175802
variable {L : Type*} [w694147 L] {Z y : w560912 L} {ξ : ℝ}

theorem w465042 (hy : y.v804745 ξ) (b : ℝ) : Z.step (b + ξ) ≤ (Z ⊞₂ y).step b := by
  have h := w560912.w570824 Z y (b + ξ) (-ξ)
  rwa [hy.low _ le_rfl, inf_top_eq, add_neg_cancel_right] at h

theorem w546197 (hy : y.v804745 ξ) (b : ℝ) : (Z ⊞₂ y).step b ≤ Z.step (b - ξ) := by
  refine w560912.w139756 (z := Z.v933416 ξ) (fun a c => ?_) b
  rcases le_or_gt c ξ with h | h
  · exact inf_le_left.trans (Z.anti (by linarith))
  · rw [hy.high c h, inf_bot_eq]
    exact bot_le

def w946033 (z : w560912 L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem w501337 (z : w560912 L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ w946033 z g r :=
  sub_nonneg.2 (w560912.w472769 (z.anti (by linarith)))

theorem w672021 {z : w560912 L} {g : ℝ} (w173738 : z.v008408 {g} = 0) : Tendsto (w946033 z g) (𝓝 0) (𝓝 0) := by
  have cont := (z.w844834 w173738).tendsto
  have low : Tendsto (fun r : ℝ => g - r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (sub_zero g)
  have high : Tendsto (fun r : ℝ => g + r) (𝓝 0) (𝓝 g) := Continuous.tendsto' (by fun_prop) _ _ (add_zero g)
  have lim := (cont.comp low).sub (cont.comp high)
  rwa [sub_self] at lim
end w175802

variable {K : Type} [Field K] {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.w392143) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).v804745 ξ)
  {ϱ : ℝ≥0} (w041845 : ϱ ≠ 0)
include hg hy w041845

omit [Fintype κ] in
theorem w819073 {b : ℝ} (j : Fin (C.n + 1)) (w278090 : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have cut : z.step (g j) = (ϱ • z).step (ϱ * g j) := by
    rw [w560912.w927538 w041845, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 w041845)]
  rcases hg j with e | e | e <;> rw [e]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  rw [cut]
  rcases le_or_gt b (ϱ * g j - ξ) with h | h
  · exact .inl fun i => ((ϱ • z).anti (by linarith)).trans (w465042 (hy i) b)
  · have h' : ϱ * g j + ξ ≤ b := not_lt.1 fun l => w278090 ⟨h, l⟩
    exact .inr fun i => (w546197 (hy i) b).trans ((ϱ • z).anti (by linarith))

theorem w414276 (w573381 : w803745 v) (hξ : 0 ≤ ξ) (b : ℝ) :
    w553964 (w104239 v fun i => (ϱ • z ⊞₂ y i).step b) - w553964 (w104239 v fun i => C.w911254 Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * w946033 z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := NNReal.coe_pos.2 w041845.bot_lt
  have nonneg : ∀ j, 0 ≤ (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      (fun _ => Fintype.card κ * w946033 z (g j) (2 * ξ / ϱ)) b := fun j =>
    indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (w501337 z _ (by positivity))) b
  by_cases w305471 : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := w305471
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => nonneg j) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    refine w323227 w573381 C (fun i => le_trans ?_ (w465042 (hy i) b))
      (fun i => (w546197 (hy i) b).trans ?_) fun k => ?_
    · rw [w560912.w927538 w041845]
      refine z.anti ?_
      rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
    · rw [w560912.w927538 w041845]
      refine z.anti ?_
      rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rcases hg k with e | e | e <;> rw [e]
      exacts [.inr le_top, .inl bot_le, (le_total _ _).imp (z.anti ·) (z.anti ·)]
  · rw [w540581 w573381 C fun j => w819073 C hg hy w041845 j fun hj => w305471 ⟨j, hj⟩, sub_self]
    exact Finset.sum_nonneg fun j _ => nonneg j

theorem w719620 (hm : M.v296260 = 1) (w573381 : w803745 v) (hξ : 0 ≤ ξ) :
    w083718 v (fun i => ϱ • z ⊞₂ y i) 0 - w083718 v (fun i => C.w267956 (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * w946033 z (g j) (2 * ξ / ϱ)) := by
  have int := w356496 hm w573381 (fun i => ϱ • z ⊞₂ y i) 0
  have w318804 := w356496 (C.w954380.v296260.trans hm) w573381 (fun i => C.w267956 (ϱ • z ⊞₂ y i)) 0
  have w818079 : ∀ j, Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => Fintype.card κ * w946033 z (g j) (2 * ξ / ϱ)) := fun j =>
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [w083718, w083718, ← integral_sub int w318804]
  refine le_of_le_of_eq (integral_mono (int.sub w318804) (integrable_finsetSum Finset.univ fun j _ => w818079 j)
    fun b => ?_) ?_
  · refine (sub_sub_sub_cancel_right _ _ _).trans_le ?_
    simp only [Pi.zero_apply, sub_zero]
    exact w414276 C hg hy w041845 w573381 hξ b
  · rw [integral_finsetSum _ fun j _ => w818079 j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
    ring

omit hg hy w041845 [Fintype ρ] [DecidableEq ρ] in
theorem w117896 (w173738 : ∀ a, z.v008408 {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * w946033 z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have radius : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / ϱ) atTop (𝓝 0) :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).const_div_atTop _
  simpa using tendsto_finsetSum Finset.univ fun j _ =>
    (((w672021 (w173738 (g j))).comp radius).const_mul (Fintype.card κ : ℝ)).const_mul (2 * ξ)

end w357961.w331419
