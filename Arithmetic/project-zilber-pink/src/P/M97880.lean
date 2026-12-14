module

public import P.M98076
public import P.M03773
public import P.M07387
public import P.M71103

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

theorem w898450 {L : Type} [w694147 L] (x : w560912 L) :
    LipschitzWith (Real.toNNReal (w225675 x)) fun y : w560912 L => w530770 x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (w603083 x)]
  exact w366186 x y y'


theorem w859788 {K : Type} [Field K] {M : w322504.{0} K} (𝔟 : w657597 M) : 𝔟 ≤ w657597.const (⊤ : M.Sub Unit) :=
  w657597.v186788.2 fun e => by rw [w657597.w951173 e]; exact le_top

theorem w995346 {K : Type} [Field K] {M : w322504.{0} K} (𝔟 : w657597 M) : w657597.const (⊥ : M.Sub Unit) ≤ 𝔟 :=
  w657597.v186788.2 fun e => by rw [w657597.w068711 e]; exact bot_le

theorem w420380 {K : Type} [Field K] (s : OnePoint K) : w904492.v749107 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem w361478 {L : Type} [w694147 L] {y : w560912 L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

end w883580
