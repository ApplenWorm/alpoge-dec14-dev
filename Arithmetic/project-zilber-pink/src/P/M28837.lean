module
public import P.M33943
public import P.M91076
public import P.M10878
public import P.M37865
public import P.M26377
public import P.M67300
public import P.M04298
public import P.M43210
public import P.M29024
public import P.M52070
public import P.M28180
public import P.M68071
public import P.M20557

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.w871671
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w883580.Cone

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : w131897 → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : w131897 → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : w131897 → ZMod (p ^ n)}

section w285870

variable {ι : Type} [Fintype ι] {U : ι → Set ℝ}

omit [Fact p.Prime] in
theorem w338988 (hUI : ∀ i, U i ⊆ v383305 p) (γ : ℕ → ι → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∉ v383305 p) :
    w626881 U γ m μ = 0 := by
  simp [w626881, w391215 (hUI _) hμ]

theorem w274385 (hW : w356041) (w262958 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ v383305 p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) :
    Integrable (fun μ => (w626881 U γ m μ : ℝ)) (w099946 p) ∧
      w254600 p (w626881 U γ m) = ∑ i, (γ m i : ℝ) * w254600 p (w868153 (U i)) := by
  have he : (fun μ => (w626881 U γ m μ : ℝ)) = fun μ => ∑ i, (γ m i : ℝ) * (w868153 (U i) μ : ℝ) := by
    funext μ; simp [w626881]
  refine ⟨?_, ?_⟩
  · rw [he]
    exact integrable_finsetSum _ fun i _ => (w602857 hW (w262958 i) (hUI i)).const_mul _
  · unfold w254600
    rw [he, integral_finsetSum _ fun i _ => (w602857 hW (w262958 i) (hUI i)).const_mul _]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem w027460 (n : ℕ) (X : ℕ → ℝ) :
    ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), X m = ∑ m ∈ Finset.range n, (m : ℝ) * X m := by
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun m => Finset.range m)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro j m
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨hj, hm, hjm⟩; exact ⟨hjm, hm⟩
    · rintro ⟨hjm, hm⟩; exact ⟨by omega, hm, hjm⟩

theorem w781044 (hW : w356041) (w262958 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ v383305 p) (γ : ℕ → ι → ℝ≥0)
    {φ : ℕ → ℝ → ℝ≥0} (hφ : w849085 n φ) (e : ℝ≥0) {C : ℕ → ℝ → ℝ≥0}
    (hC : ∀ m, ∀ μ ∈ v383305 p, w098111 n U γ φ m μ + e * w626881 U γ m μ = C m μ) :
    v296260 p n C = v296260 p n φ + ∑ m ∈ Finset.range n, ((m : ℝ) + e) * w254600 p (w626881 U γ m) := by
  obtain ⟨w584886, ⟨B, hB⟩, -, -⟩ := hφ
  have hj : ∀ j, w254600 p (w883580.v036057 p (C j)) = w254600 p (w883580.v036057 p (φ j)) +
      ∑ m ∈ (Finset.range n).filter (j < ·), w254600 p (w626881 U γ m) + e * w254600 p (w626881 U γ j) := by
    intro j
    have hf : (fun μ => (w883580.v036057 p (C j) μ : ℝ)) = fun μ => ((w883580.v036057 p (φ j) μ : ℝ) +
        ∑ m ∈ (Finset.range n).filter (j < ·), (w626881 U γ m μ : ℝ)) + e * (w626881 U γ j μ : ℝ) := by
      funext μ
      by_cases hμ : μ ∈ v383305 p
      · simp only [w883580.v036057, Set.indicator_of_mem hμ]
        rw [← hC j μ hμ]
        simp [w098111]
      · simp [w883580.v036057, Set.indicator_of_notMem hμ, w338988 hUI γ _ hμ]
    have hi1 := w297581 (p := p) (w584886 j) (C := B) fun μ _ => hB j μ
    have w264240 : Integrable (fun μ => ∑ m ∈ (Finset.range n).filter (j < ·), (w626881 U γ m μ : ℝ)) (w099946 p) :=
      integrable_finsetSum _ fun m _ => (w274385 hW w262958 hUI γ m).1
    have h3 := (w274385 hW w262958 hUI γ j).1.const_mul (e : ℝ)
    unfold w254600
    rw [hf]
    calc ∫ μ, ((w883580.v036057 p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (w626881 U γ m μ : ℝ) +
            e * (w626881 U γ j μ : ℝ)) ∂w099946 p
        = ∫ μ, ((w883580.v036057 p (φ j) μ : ℝ) + ∑ m ∈ (Finset.range n).filter (j < ·), (w626881 U γ m μ : ℝ)) ∂w099946 p +
            ∫ μ, e * (w626881 U γ j μ : ℝ) ∂w099946 p := integral_add (hi1.add w264240) h3
      _ = _ := by
        rw [integral_add hi1 w264240, integral_finsetSum _ fun m _ => (w274385 hW w262958 hUI γ m).1,
          integral_const_mul]
  unfold w883580.Cone.v296260
  simp only [hj, Finset.sum_add_distrib, w027460, ← Finset.mul_sum]
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem w101523 (hUI : ∀ i, U i ⊆ v383305 p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ v383305 p, c * w626881 U γ m μ = g μ) :
    w254600 p (w883580.v036057 p g) = c * w254600 p (w626881 U γ m) := by
  have hf : (fun μ => (w883580.v036057 p g μ : ℝ)) = fun μ => (c : ℝ) * (w626881 U γ m μ : ℝ) := by
    funext μ
    by_cases hμ : μ ∈ v383305 p
    · simp only [w883580.v036057, Set.indicator_of_mem hμ, ← hg μ hμ, NNReal.coe_mul]
    · simp [w883580.v036057, Set.indicator_of_notMem hμ, w338988 hUI γ _ hμ]
  unfold w254600
  rw [hf, integral_const_mul]

theorem w297525 (hW : w356041) (w262958 : ∀ i, MeasurableSet (U i)) (hUI : ∀ i, U i ⊆ v383305 p) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) (c : ℝ≥0) {g : ℝ → ℝ≥0} (hg : ∀ μ ∈ v383305 p, c * w626881 U γ m μ = g μ) (t : ℝ≥0) {hi : ι → ℝ}
    (w340323 : ∀ i, ∀ μ ∈ U i, μ ≤ hi i) :
    w025060 p (w883580.v036057 p g) (w883580.v036057 p fun μ => min t μ.toNNReal) ≤
      c * ∑ i, (γ m i : ℝ) * ((min t (hi i).toNNReal : ℝ≥0) : ℝ) * w254600 p (w868153 (U i)) := by
  set w : ℝ → ℝ := fun μ => (w883580.v036057 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ) with hw
  have w554065 : Measurable w :=
    measurable_coe_nnreal_real.comp ((measurable_const.min measurable_real_toNNReal).indicator w196528)
  have hwb : ∀ μ, 0 ≤ w μ ∧ w μ ≤ t := fun μ => by
    refine ⟨NNReal.coe_nonneg _, ?_⟩
    by_cases hμ : μ ∈ v383305 p
    · simp only [hw, w883580.v036057, Set.indicator_of_mem hμ, NNReal.coe_min]; exact min_le_left _ _
    · simp [hw, w883580.v036057, Set.indicator_of_notMem hμ]
  have hf : (fun μ => (w883580.v036057 p g μ : ℝ) * (w883580.v036057 p (fun μ : ℝ => min t μ.toNNReal) μ : ℝ)) =
      fun μ => (c : ℝ) * ∑ i, (γ m i : ℝ) * ((w868153 (U i) μ : ℝ) * w μ) := by
    funext μ
    by_cases hμ : μ ∈ v383305 p
    · simp only [hw]
      rw [show (w883580.v036057 p g μ : ℝ) = g μ by simp [w883580.v036057, Set.indicator_of_mem hμ], ← hg μ hμ]
      simp only [w626881, NNReal.coe_mul, NNReal.coe_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    · simp [hw, w883580.v036057, Set.indicator_of_notMem hμ, w391215 (hUI _) hμ]
  have hint : ∀ i, Integrable (fun μ => (w868153 (U i) μ : ℝ) * w μ) (w099946 p) := fun i =>
    w946578 (p := p) ((measurable_coe_nnreal_real.comp (w339580 (w262958 i))).mul w554065) (p * t) fun μ => by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg (hwb μ).1]
      exact mul_le_mul (w159508 hW (hUI i) μ) (hwb μ).2 (hwb μ).1 (Nat.cast_nonneg p)
  unfold w025060
  rw [hf, integral_const_mul, integral_finsetSum _ fun i _ => (hint i).const_mul _]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) c.2
  rw [integral_const_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (γ m i).2
  unfold w254600
  rw [← integral_const_mul]
  refine integral_mono (hint i) ((w602857 hW (w262958 i) (hUI i)).const_mul _) fun μ => ?_
  by_cases hμ : μ ∈ U i
  · have w590971 := hUI i hμ
    have hμ0 : 0 ≤ μ := by linarith [w590971.1]
    simp only [hw, w883580.v036057, Set.indicator_of_mem w590971, w868153, Set.indicator_of_mem hμ, NNReal.coe_min,
      Real.coe_toNNReal _ hμ0]
    have h1 : min (t : ℝ) μ ≤ min (t : ℝ) ((hi i).toNNReal : ℝ) :=
      min_le_min_left _ ((w340323 i μ hμ).trans (Real.le_coe_toNNReal _))
    nlinarith
  · simp [w868153, Set.indicator_of_notMem hμ]

end w285870

end w883580.w871671
