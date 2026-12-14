module
public import P.M07717
public import P.M17391
public import P.M08063
public import P.M67410
public import P.M69846
public import P.M70872
public import P.M47195
public import P.M57924
public import P.M29175
import P.M74183

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466 w883580.v088177 w883580.w613055

theorem w566519.w116708 (g : w566519) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.w158275 i) (hj : μ ∈ g.w158275 j) :
    i = j := by
  have key : ∀ {i j : ℕ}, i < j → μ ∈ g.w158275 i → μ ∈ g.w158275 j → False := by
    intro i j hij hi hj
    have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      exact mul_le_mul_of_nonneg_right this g.w890138.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.w751549.le
    simp only [w566519.w158275, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

theorem w566519.w190785 (g : w566519) {i : ℕ} {μ : ℝ} (hi : μ ∈ g.w158275 i) : g.β < μ := by
  have h0 : (0 : ℝ) ≤ i * g.η := mul_nonneg (Nat.cast_nonneg i) g.w890138.le
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) := le_mul_of_one_le_right g.w751549.le (Real.one_le_exp h0)
  simp only [w566519.w158275, Set.mem_Ioc] at hi
  linarith [hi.1]

theorem w566519.w773715 (g : w566519) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.w158275 i) :
    μ ≤ g.β * Real.exp (j * g.η) := by
  have h1 : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact mul_le_mul_of_nonneg_right this g.w890138.le
  have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.w751549.le
  simp only [w566519.w158275, Set.mem_Ioc] at hi
  linarith [hi.2]

namespace v298554
variable {g : w566519} {L : ℕ} (t : v298554 g L)

theorem w769653 (j d : ℕ) (μ : ℝ) : t.w114037 j d μ ≤ 1 := by
  unfold v298554.w114037
  by_cases hμ : ∃ i ∈ Finset.range j, μ ∈ g.w158275 i
  · obtain ⟨i₀, hi₀, w494011⟩ := hμ
    rw [Finset.sum_eq_single i₀]
    · split_ifs
      · simp [Set.indicator_apply, w494011]
      · exact zero_le_one
    · intro b _ w713276
      have hb : μ ∉ g.w158275 b := fun h => w713276 (g.w116708 h w494011)
      simp [Set.indicator_apply, hb]
    · intro h
      exact absurd hi₀ h
  · push_neg at hμ
    rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro i hi
      simp [Set.indicator_apply, hμ i hi]

theorem w762639 (i : ℕ) : t.w721853 i ≤ t.n := by
  unfold v298554.w721853 v298554.n
  exact le_trans (Nat.sub_le _ _) (t.anti (Nat.zero_le i))

theorem w401036 (j : ℕ) {n : ℕ} (hn : t.n ≤ n) : w849085 n (t.w114037 j) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => t.w769653 j d μ⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold v298554.w114037
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases h : d < t.w721853 i
    · simp only [h, if_true]
      exact measurable_const.indicator (by unfold w566519.w158275; exact measurableSet_Ioc)
    · simp only [h, if_false]
      exact measurable_const
  · unfold v298554.w114037
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < t.w721853 i
    · have h2 : d < t.w721853 i := by omega
      simp only [h1, h2, if_true, le_refl]
    · simp only [h1, if_false]
      exact bot_le
  · funext μ
    simp only [v298554.w114037, Pi.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ d < t.w721853 i := by have := t.w762639 i; omega
    simp [this]

end v298554

theorem w925939 {m : ℕ} (hm : 4 ≤ m) : w985889 (w592532 m) ≤ m := by
  unfold w985889 w592532
  omega

theorem w814418 {m k : ℕ} {wd r μ : ℝ} (hm : 4 ≤ m) (w721472 : 0 < wd) (hr : 0 < r)
    (hk : 1 ≤ k) {i : ℕ} (hi : 2 * m ≤ i) : w698318 m k wd r μ i = 0 := by
  by_cases hμ : μ ≤ r * wd / (2 * k)
  · exact w080567 w721472 hr hk hμ i
  · push_neg at hμ
    have hpos : 0 < r * wd / (2 * k) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    have hμ0 : 0 < μ / (r * wd) := div_pos (by linarith) (mul_pos hr w721472)
    have hw : (w985889 (w592532 m) : ℝ) ≤ m := by exact_mod_cast w925939 hm
    have hmi : (2 * m : ℝ) ≤ i := by exact_mod_cast hi
    have w220255 : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have w430034 : (w985889 (w592532 m) : ℝ) / 8 + 2 ≤ i := by linarith
    have h0 := w052259 hμ0 w430034
    have h1 := w071445 m k w721472 hr μ i
    rw [h0] at h1
    exact le_antisymm h1 (w685803 m k wd r μ i)

theorem w964811 {m k : ℕ} {wd r : ℝ} (hm : 12 ≤ m) (w721472 : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (A a : ℕ) :
    w849085 (2 * m) fun i μ => (v117186 A a (w698318 m k wd r μ i / w039292 (w592532 m))).toNNReal := by
  have w976298 : 0 < w039292 (w592532 m) := w334753.w671641 (by unfold w592532; omega)
  apply w700006 (g := fun μ i => v117186 A a (w698318 m k wd r μ i / w039292 (w592532 m))) (C := 1)
  · intro i
    exact w684448 A a ((w410597 m k wd r i).div_const _)
  · intro i μ
    exact w440569 A a _
  · intro μ i
    have h := w261780 m k wd r μ (Nat.le_succ i)
    have h' : w698318 m k wd r μ (i + 1) / w039292 (w592532 m) ≤
        w698318 m k wd r μ i / w039292 (w592532 m) := div_le_div_of_nonneg_right h w976298.le
    unfold v117186
    refine min_le_min_left _ (max_le_max ?_ le_rfl)
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    nlinarith
  · intro μ i hi
    rw [w814418 (by omega) w721472 hr hk hi, zero_div, w453870]

theorem w675189 (A α : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    w849085 1 (w710744 fun μ => (v117186 A α (φ μ)).toNNReal) :=
  w228168 (w684448 A α hφ).real_toNNReal
    ⟨1, fun μ => by simpa using w440569 A α (φ μ)⟩

section w492574
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

end w492574

end w883580
