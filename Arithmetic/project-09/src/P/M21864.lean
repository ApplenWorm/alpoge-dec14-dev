module

public import P.M33397
import P.M19940

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem w789014 (j s : B → ℕ) :
    Fintype.card (w720778 p j s) = {I : w846893.v174850 (w088082 j) | ∀ β, w846893.w731930 p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)

private theorem w829813 (j s : B → ℕ) : 0 < Fintype.card (w720778 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [w846893.w731930]⟩⟩

theorem w835659 (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : w322504.{0} (w646443 p)) (w : v501792 M j c), Nonempty (w277862 w s η) := by
  obtain ⟨s, w373745⟩ := w885466 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← w789014 j s, ← w789014 j fun β => s β + c * p ^ j β] at w373745
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (w720778 p j s) := Nat.cast_pos.2 (w829813 j s)
  obtain ⟨C⟩ := w855205 w s
  obtain ⟨Z⟩ : Nonempty (w921888.w156643 C.𝕄 (Fintype.card (w720778 p j s) : ℝ)⁻¹) :=
    w921888.w931817 C.𝕄 (Fintype.card (w720778 p j s) : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (w829813 j s).ne'))
  obtain ⟨a, ha⟩ := w921888.w237794 C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.v451103, lift_top := Z.v377980
            w649978 S := ?_, w459166 S := ?_, w575121 := ha.w575121 bound, w380272 := ha.w380272 bound, move := ha.move }⟩
  ·
    let incl : w720778 p j s → w720778 p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.w442007 (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ w553964 S := ENNReal.toReal_nonneg
    refine (Z.w534050 (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 w373745) nonneg

end w357961.w560388.w779380
