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
  rw [Z.left (b - ξ), w560912.w823686]
  refine le_iInf₂ fun c hc => iInf₂_le_of_le (c + ξ) (mem_Iio.2 (by linarith [mem_Iio.1 hc])) (iSup_le fun a => ?_)
  rcases le_or_gt c a with h | h
  · exact inf_le_left.trans (Z.anti h)
  · rw [hy.high _ (by linarith), inf_bot_eq]
    exact bot_le

private theorem w927646 {ϱ : ℝ≥0} (w041845 : ϱ ≠ 0) (hy : y.v804745 ξ) (b : ℝ) :
    Z.step ((b + ξ) / ϱ) ≤ (ϱ • Z ⊞₂ y).step b :=
  w560912.w927538 w041845 Z _ ▸ w465042 hy b

private theorem w329785 {ϱ : ℝ≥0} (w041845 : ϱ ≠ 0) (hy : y.v804745 ξ) (b : ℝ) :
    (ϱ • Z ⊞₂ y).step b ≤ Z.step ((b - ξ) / ϱ) :=
  w560912.w927538 w041845 Z _ ▸ w546197 hy b

def w946033 (z : w560912 L) (g r : ℝ) : ℝ := val (z.step (g - r)) - val (z.step (g + r))

theorem w501337 (z : w560912 L) (g : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ w946033 z g r :=
  sub_nonneg.2 (w560912.w472769 (z.anti (by linarith)))

theorem w672021 {z : w560912 L} {g : ℝ} (w173738 : z.v008408 {g} = 0) : Tendsto (w946033 z g) (𝓝 0) (𝓝 0) := by
  have c := (w560912.w844834 z w173738).tendsto
  have h := (c.comp ((continuous_sub_left g).tendsto' 0 g (sub_zero g))).sub
    (c.comp ((by fun_prop : Continuous (g + ·)).tendsto' 0 g (add_zero g)))
  rwa [sub_self] at h
end w175802

variable {K : Type} [Field K] {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} (C : M.w392143) {z : M.F} {g : Fin (C.n + 1) → ℝ}
  (hg : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step (g j)) {y : κ → M.F} {ξ : ℝ} (hy : ∀ i, (y i).v804745 ξ)
  {ϱ : ℝ≥0} (w041845 : ϱ ≠ 0)
include hg hy w041845

omit [Fintype κ] in
theorem w819073 {b : ℝ} (j : Fin (C.n + 1)) (w278090 : b ∉ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)) :
    (∀ i, C.c j ≤ (ϱ • z ⊞₂ y i).step b) ∨ ∀ i, (ϱ • z ⊞₂ y i).step b ≤ C.c j := by
  have pos : (0 : ℝ) < ϱ := by positivity
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at w278090
  rcases hg j with h | h | h <;> rw [h]
  · exact .inr fun _ => le_top
  · exact .inl fun _ => bot_le
  · refine w278090.imp (fun l i => (z.anti ?_).trans (w927646 w041845 (hy i) b)) fun l i => (w329785 w041845 (hy i) b).trans (z.anti ?_)
    · exact (div_le_iff₀ pos).2 (by linarith)
    · exact (le_div_iff₀ pos).2 (by linarith)

theorem w414276 (w573381 : w803745 v) (hξ : 0 ≤ ξ) (b : ℝ) :
    w553964 (w104239 v fun i => (ϱ • z ⊞₂ y i).step b) - w553964 (w104239 v fun i => C.w911254 Unit ((ϱ • z ⊞₂ y i).step b)) ≤
      ∑ j, (Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator (fun _ => Fintype.card κ * w946033 z (g j) (2 * ξ / ϱ)) b := by
  have pos : (0 : ℝ) < ϱ := by positivity
  have term (j) : 0 ≤ (Fintype.card κ : ℝ) * w946033 z (g j) (2 * ξ / ϱ) :=
    mul_nonneg (Nat.cast_nonneg _) (w501337 z _ (by positivity))
  by_cases w305471 : ∃ j, b ∈ Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)
  · obtain ⟨j, hj⟩ := w305471
    have cmp (k) : C.c k ≤ z.step ((b + ξ) / ϱ) ∨ z.step ((b + ξ) / ϱ) ≤ C.c k := by
      rcases hg k with h | h | h <;> rw [h]
      exacts [.inr le_top, .inl bot_le, (le_total _ (g k)).imp (z.anti ·) (z.anti ·)]
    refine (w323227 w573381 C (fun i => w927646 w041845 (hy i) b) (fun i => w329785 w041845 (hy i) b) cmp).trans ?_
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => indicator_nonneg (fun _ _ => term k) b) (Finset.mem_univ j))
    rw [indicator_of_mem hj]
    gcongr
    refine sub_le_sub (w560912.w472769 (z.anti ?_)) (w560912.w472769 (z.anti ?_))
    · rw [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.1]
    · rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
      linarith [hj.2]
  · push Not at w305471
    rw [w540581 w573381 C fun k => w819073 C hg hy w041845 k (w305471 k), sub_self]
    exact Finset.sum_nonneg fun k _ => indicator_nonneg (fun _ _ => term k) b

theorem w719620 (hm : M.v296260 = 1) (w573381 : w803745 v) (hξ : 0 ≤ ξ) :
    w083718 v (fun i => ϱ • z ⊞₂ y i) 0 - w083718 v (fun i => C.w267956 (ϱ • z ⊞₂ y i)) 0 ≤
      ∑ j, 2 * ξ * (Fintype.card κ * w946033 z (g j) (2 * ξ / ϱ)) := by
  have hm' : C.w779923.v296260 = 1 := by
    rw [← hm]
    show w553964 (⊤ : C.w779923.Sub Unit) = w553964 (⊤ : M.Sub Unit)
    rw [← (C.w473766 Unit).choose_spec.2.1]
    exact (C.w473766 Unit).choose_spec.1 ⊤
  have I₁ := w356496 hm w573381 (fun i => ϱ • z ⊞₂ y i) 0
  have I₂ := w356496 hm' w573381 (fun i => C.w267956 (ϱ • z ⊞₂ y i)) 0
  have I₃ (j) : Integrable ((Ioo (ϱ * g j - ξ) (ϱ * g j + ξ)).indicator
      fun _ => (Fintype.card κ : ℝ) * w946033 z (g j) (2 * ξ / ϱ)) :=
    (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
  rw [w083718, w083718, ← integral_sub I₁ I₂]
  refine (integral_mono (I₁.sub I₂) (integrable_finsetSum .univ fun j _ => I₃ j) fun b => ?_).trans_eq ?_
  · have := w414276 C hg hy w041845 w573381 hξ b
    simp only [w704412, Pi.sub_apply, Pi.zero_apply, sub_zero, sub_sub_sub_cancel_right]
    exact this
  rw [integral_finsetSum _ fun j _ => I₃ j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  ring

omit hg hy w041845 [Fintype ρ] [DecidableEq ρ] in
theorem w117896 (w173738 : ∀ a, z.v008408 {a} = 0) :
    Tendsto (fun ϱ : ℝ≥0 => ∑ j, 2 * ξ * (Fintype.card κ * w946033 z (g j) (2 * ξ / ϱ))) atTop (𝓝 0) := by
  have r : Tendsto (fun ϱ : ℝ≥0 => 2 * ξ / (ϱ : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id)
  simpa using tendsto_finsetSum _ fun j _ => (((w672021 (w173738 (g j))).comp r).const_mul _).const_mul _

end w357961.w331419
