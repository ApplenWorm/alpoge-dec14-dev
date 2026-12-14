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

private theorem w074121 {L : Type} [w694147 L] (z : w560912 L) :
    z.v008408 = (w560912.w663959 z 0).map fun q => q.1 - q.2 := by
  have e := congrArg (Measure.map fun q : ℝ × ℝ => 2 * q.1 - q.2) (w560912.w693026 z 0)
  rw [w360789, w560912.w494806, Measure.map_map, Measure.map_map] at e
  · simpa only [Function.comp_def, two_mul, add_sub_cancel_right, add_sub_add_left_eq_sub,
      Measure.map_id'] using e
  all_goals fun_prop

section w272108

variable {d : w322504.w976979 M N} {V : M.F} {V' : N.F} (h : w322504.w344565 d V V')
include h

theorem w109862 (x : M.F) : (d.w392085 x ⊞₂ V').v008408 = w483066 x V := by
  have e := w672475 V' (d.w392085 x) (d.w392085 V)
    (h.w224517.symm.w772878 (h.w990904 x).symm (h.w990904 V).symm)
  rw [h.w224517] at e
  rw [w074121, ← w483066, e, w483066, w483066]
  exact congrArg _ (w560912.w202104 _ _ _ (h.w360990 x).le)

theorem w153796 (x y : M.F) : dist (d.w392085 x ⊞₂ V') (d.w392085 y ⊞₂ V') = w831518 V x y := by
  rw [h.w224517.symm.w933315 (h.w990904 x).symm (h.w990904 y).symm, h.w675766]
  rfl

theorem w419447 (u : M.F) : d.w392085 (u ⊞₂ V) ⊞₂ V' = d.w392085 u := by
  rw [d.w939713 (h.w360990 u), h.w224517.w527326 (h.w990904 u)]

theorem w652214 (x : M.F) (A : ℝ) : dist (d.w392085 x ⊞₂ V') ((d.w392085 x ⊞₂ V').v311397 A.toNNReal) ^ 2
    ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂w483066 x V := by
  rw [w560912.w387374, w109862 h]
  exact integral_mono (w055887 (w045709 _ _) _)
    (w055887 (w045709 _ _) A) fun t => by gcongr; exact Real.le_coe_toNNReal A

end w272108

theorem w726949 {I : Type} {𝒰 : Ultrafilter I} {P : I → w322504.{0} K}
    (U : w322504.v821677 𝒰 P N) {Γ : Type} [Group Γ] (H : I → Subgroup Γ)
    (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i) (b : ∀ i, w322504.w696799 (H i) (P i)) :
    ∃ (B : w322504.w696799 Γ N) (π : Γ → ∀ i, H i), (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.v500975 S) =
        U.v500975 fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨c, hc⟩ := U.w677320 b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i h => by simp [π, h]
  have mul : ∀ g h, c.hom (π (g * h)) = c.hom (π g * π h) := fun g h => v747052.Hom.ext fun ι _ A => by
    obtain ⟨S, rfl⟩ := U.w576980 A
    rw [hc, hc]
    refine U.w987675 ((((hπ g).and (hπ h)).and (hπ (g * h))).mono fun i e => ?_)
    rw [(Subtype.ext (by rw [e.2, Pi.mul_apply, Subgroup.coe_mul, e.1.1, e.1.2]) :
      π (g * h) i = (π g * π h) i)]
  refine ⟨⟨⟨fun g => c.hom (π g), fun ι _ A => ?_,
    fun g h ι _ A => by rw [mul]; exact c.mul _ _ ι A⟩, fun g => c.w553964 (π g)⟩, π, hπ,
    fun g ι _ S => hc (π g) ι S⟩
  rw [show π 1 = 1 from funext fun i => Subtype.ext (by simp [π])]; exact c.one ι A

end w357961.w080701.w138473
