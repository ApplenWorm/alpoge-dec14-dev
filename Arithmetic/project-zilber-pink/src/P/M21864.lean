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
    Fintype.card (w720778 p j s) =
      {I : w846893.v174850 (w088082 j) | ∀ β, w846893.w731930 p I β ≤ s β}.ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  rfl

private theorem w829813 (j s : B → ℕ) : 0 < Fintype.card (w720778 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [w846893.w731930]⟩⟩

theorem w835659 (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : w322504.{0} (w646443 p)) (w : v501792 M j c), Nonempty (w277862 w s η) := by
  obtain ⟨s₀, w373745⟩ := w885466 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  refine ⟨Finset.univ.sup fun β => s₀ β + c * p ^ j β, fun M w => ?_⟩
  have ht : ∀ β, s₀ β + c * p ^ j β ≤ Finset.univ.sup fun β => s₀ β + c * p ^ j β :=
    fun β => Finset.le_sup (f := fun β => s₀ β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (w720778 p j s₀) := by exact_mod_cast w829813 j s₀
  obtain ⟨C⟩ := w855205 w s₀
  obtain ⟨Z⟩ := w921888.w931817 C.𝕄 (Fintype.card (w720778 p j s₀) : ℝ≥0)⁻¹
    (inv_ne_zero (Nat.cast_ne_zero.2 (w829813 j s₀).ne'))
  obtain ⟨a, ha⟩ := w921888.w237794 C Z
  have hr : (((Fintype.card (w720778 p j s₀) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) =
      (Fintype.card (w720778 p j s₀) : ℝ)⁻¹ := by simp
  refine ⟨{
    N := Z.N
    a := a
    lift := Z.lift
    lift_inf := Z.v451103
    lift_top := Z.v377980
    w649978 := fun S => ?_
    w459166 := fun S => ?_
    w575121 := ha.w575121 ht
    w380272 := ha.w380272 ht
    move := ha.move }⟩
  · have := Z.w442007 (ι := w720778 p j s₀) (NNReal.coe_nonneg _)
      (f := fun I => ⟨I.1, fun β => (I.2 β).trans (Nat.le_add_right _ _)⟩)
      (fun _ _ e => Subtype.ext (Subtype.mk.inj e))
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (by rw [← e]; exact I'.2)) S
    refine le_of_eq_of_le ?_ this
    rw [hr, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul]
  · have := Z.w534050 (NNReal.coe_nonneg _) S
    refine this.trans ?_
    rw [hr, ← mul_assoc, ← div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    rw [div_le_iff₀ pos, w789014, w789014]
    exact w373745

end w357961.w560388.w779380
