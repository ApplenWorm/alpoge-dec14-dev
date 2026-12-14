module

public import P.M15144
public import P.M57263

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w138473
open w903466 v767560
variable {K : Type} [Field K] {M N : w322504.{0} K}

section w272108
variable {d : w322504.w976979 M N} {V : M.F} {V' : N.F} (h : w322504.w344565 d V V')
include h

theorem w109862 (x : M.F) : (d.w392085 x ⊞₂ V').v008408 = w483066 x V := by
  have pair : w560912.w663959 (d.w392085 x) (d.w392085 V) = w560912.w663959 x V := w560912.w202104 _ _ _ (h.w360990 x).le
  have back : d.w392085 V ⊞₂ (d.w392085 x ⊞₂ V') = d.w392085 x := by
    rw [w661912]; exact h.w224517.symm.w527326 (h.w990904 x).symm
  have sum := w560912.w693026 (d.w392085 V) (d.w392085 x ⊞₂ V')
  rw [back] at sum
  rw [w483066, ← pair, w560912.w240448, sum, ← w560912.w362420 (d.w392085 V), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext q
  simp

theorem w153796 (x y : M.F) : dist (d.w392085 x ⊞₂ V') (d.w392085 y ⊞₂ V') = w831518 V x y := by
  rw [h.w224517.symm.w933315 (h.w990904 x).symm (h.w990904 y).symm, w271828 h]

theorem w419447 (u : M.F) : d.w392085 (u ⊞₂ V) ⊞₂ V' = d.w392085 u := by
  rw [d.w939713 (h.w360990 u), h.w224517.w527326 (h.w990904 u)]

theorem w652214 (x : M.F) (A : ℝ) :
    dist (d.w392085 x ⊞₂ V') ((d.w392085 x ⊞₂ V').v311397 A.toNNReal) ^ 2 ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂w483066 x V := by
  rw [w560912.w387374, w109862 h]
  refine integral_mono (w055887 (w045709 x V) _) (w055887 (w045709 x V) _) fun t => ?_
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (by linarith [Real.le_coe_toNNReal A])) 2
end w272108

theorem w726949 {I : Type} {𝒰 : Ultrafilter I} {P : I → w322504.{0} K} (U : w322504.v821677 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, w322504.w696799 (H i) (P i)) : ∃ (B : w322504.w696799 Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.v500975 S) = U.v500975 fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.w677320 b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.w576980 S
    rw [hB, hB]
    exact U.w987675 (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.w553964 (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

end w357961.w080701.w138473
