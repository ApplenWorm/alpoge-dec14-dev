module
public import P.M41336

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w388037
open w903466 w904492

section Cone
variable {X : Type*} [MetricSpace X] [w903466 X] {α : Type*} {l : Filter α}

theorem w823548 {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (c⁻¹ • ·) h

theorem w279163 {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  have hc' := NNReal.tendsto_coe.2 hc
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => (dist_triangle _ (c i • x') _).trans_eq
    (by rw [w889043, w373261])) ?_
  simpa using (hc'.mul hx).add ((hc'.sub_const (c' : ℝ)).abs.mul_const (dist x' 0))

theorem w369078 [v767560 X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  exact w279163 tendsto_const_nhds
    (v767560.w056797 hx hy tendsto_const_nhds (fun _ => h) h)
end Cone

theorem w460202 (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.2).comp (w077985 p)

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w374423 {M' : w322504.{0} K} (d : w322504.w976979 M M') {z : M.F} {R : ℕ} (h : w327685 z R) :
    w327685 (d.w392085 z) R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [w322504.w976979.w120855]
  · exact congrArg _ (h1 a)
  · rw [h2, d.w572680]
  · rw [h3, d.w119263]

end w357961.w080701.w388037
