module
public import P.M04298
public import P.M94598
public import P.M91076
public import P.M73033

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w552995
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

theorem w462104 {U : Set ℝ} (hU : MeasurableSet U) : Measurable (w868153 U) :=
  measurable_real_toNNReal.indicator hU

theorem w404944 {U : Set ℝ} {lo hi : ℝ} (w930454 : U ⊆ Set.Icc lo hi) (μ : ℝ) : w868153 U μ ≤ hi.toNNReal := by
  unfold w868153
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal (w930454 h).2
  · rw [Set.indicator_of_notMem h]
    positivity

theorem w253841 {U : Set ℝ} (hU : MeasurableSet U) {lo hi : ℝ} (w930454 : U ⊆ Set.Icc lo hi)
    {f : ℕ → ℝ≥0} (hf1 : ∀ i, f i ≤ 1) (w741467 : ∀ i, f (i + 1) ≤ f i) (w029106 : ∀ i, n ≤ i → f i = 0) :
    w849085 n fun i => f i • w868153 U := by
  refine ⟨fun i => (w462104 hU).const_smul _, ⟨hi.toNNReal, fun i μ => ?_⟩, fun i μ => ?_,
    fun i hi' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc f i * w868153 U μ ≤ 1 * w868153 U μ := mul_le_mul_of_nonneg_right (hf1 i) (by positivity)
      _ ≤ hi.toNNReal := by rw [one_mul]; exact w404944 w930454 μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (w741467 i) (by positivity)
  · funext μ
    simp [w029106 i hi']

theorem w998725 {m n : ℕ} (hm : m < n) (F : ℕ → ℝ) (A B : ℝ)
    (hF : ∀ i, F i = if i < m then A else if i = m then B else 0) :
    ∑ i ∈ Finset.range n, F i = m * A + B := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge m n with h | h
    · rw [ih h, hF n]
      simp [show ¬n < m by omega, show n ≠ m by omega]
    · obtain rfl : m = n := by omega
      have hs : ∑ i ∈ Finset.range m, F i = m * A := by
        rw [Finset.sum_congr rfl (g := fun _ => A) fun i hi => by simp [hF i, Finset.mem_range.1 hi]]
        simp
      rw [hs, hF m]
      simp

omit [Fact p.Prime] in
theorem w714753 [Fact p.Prime] (γ γ' : ℝ → ℝ≥0) : w025060 p γ γ' = w025060 p γ' γ := by
  unfold w025060
  simp only [mul_comm]

theorem w945975 {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (i : ℕ) : w485894 p (w883580.v036057 p (a i)) := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨(ha.1 i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold w883580.v036057
  by_cases h : μ ∈ v383305 p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; positivity

theorem w792968 {x y z : ℕ → ℝ → ℝ≥0} (hx : w849085 n x) (hy : w849085 n y) (hz : w849085 n z)
    (θ : ℝ≥0) : v376252 p n (θ • x + y) z = θ * v376252 p n x z + v376252 p n y z := by
  unfold v376252
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : w883580.v036057 p ((θ • x + y) i) = θ • w883580.v036057 p (x i) + w883580.v036057 p (y i) := by
    unfold w883580.v036057
    funext μ
    by_cases h : μ ∈ v383305 p <;> simp [h]
  have w551663 : w485894 p (θ • w883580.v036057 p (x i)) := by
    obtain ⟨h1, B, hB⟩ := w945975 (p := p) hx i
    refine ⟨h1.const_smul θ, θ * B, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB ⟨μ, hμ, rfl⟩) (by positivity)
  rw [hc, w714753, w298957 w551663 (w945975 hy i) (w945975 hz i), w714753,
    w714753 (w883580.v036057 p (z i)) (w883580.v036057 p (y i))]
  congr 1
  unfold w025060
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

end w883580.w552995
