import P.M50007
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace w403962.w290609.w647378
open NumberField Module w702762

def v965315 : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift

def v243971 (K : w061165) : K.1 →+* ℂ := v965315.toRingHom.comp K.1.val.toRingHom

theorem w070944 (K : w061165) {ι : Type} (α : ι → K.1)
    (h : IntermediateField.adjoin ℚ (Set.range α) = ⊤) :
    K.1 = IntermediateField.adjoin ℚ (Set.range fun i => (α i : AlgebraicClosure ℚ)) := by
  calc K.1 = IntermediateField.lift (⊤ : IntermediateField ℚ K.1) :=
        (IntermediateField.lift_top (K := K.1)).symm
    _ = IntermediateField.lift (IntermediateField.adjoin ℚ (Set.range α)) := by rw [h]
    _ = IntermediateField.adjoin ℚ (Subtype.val '' Set.range α) :=
        IntermediateField.lift_adjoin (K := K.1) (S := Set.range α)
    _ = _ := by rw [← Set.range_comp]; rfl

theorem w246964 {S : Set w061165} {B : ℝ}
    (h : ∀ t : Finset w061165, ↑t ⊆ S → (t.card : ℝ) ≤ B) :
    w468562 S B := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊B⌋₊ + 1)
    have h1 := h t ht
    rw [hcard] at h1
    have h2 : (0 : ℝ) ≤ B := le_trans (Nat.cast_nonneg _) h1
    have h3 := Nat.lt_floor_add_one B
    push_cast at h1
    linarith
  refine ⟨hfin, ?_⟩
  have := h hfin.toFinset (by simp)
  rwa [Set.ncard_eq_toFinset_card S hfin]

theorem w678574 (K : Type) [Field K] [NumberField K] : (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have h := discr_ne_zero K
  have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs h
  exact_mod_cast this

end w403962.w290609.w647378
