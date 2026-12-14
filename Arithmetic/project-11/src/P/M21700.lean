module

public import P.M09312
public import P.M35296

@[expose] public section

open scoped ENNReal

noncomputable section

namespace w357961.w927660
open v556251 v517067

variable {T : v556251} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem w479343 (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) : T.rel S (T.w247121 φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (w440189 ho hφ) (T.w895721 S le_sup_right)

theorem w713315 (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.w247121 φ Z) ≤ T.rel X (T.w247121 φ Y) + T.rel Y (T.w247121 φ Z) := by
  refine (T.w668624 X (T.w247121 φ Y) _).trans_eq (congrArg _ ?_)
  rw [w247121, sup_comm]
  exact T.w513545 le_sup_right Y

theorem w859709 (B S S' X : T.Sub ι) : T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') := by
  rw [add_comm]
  exact (T.w668624 B (S ⊔ S') X).trans
    (add_le_add le_rfl (le_self_add.trans (T.w025143 S S' X)))

private theorem w449074 (X Y Y' : T.Sub ι) : T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' := by
  refine (T.w668624 X (X ⊓ Y') _).trans ?_
  rw [T.w961613, add_comm]
  exact add_le_add (T.w800780 X Y Y') le_rfl

private theorem w868282 (h : T.v229830 S) (hφ : 0 ≤ φ) :
    T.rel S (T.w857491 φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.v857391 S) := by
  rw [← w212837 h.2.1 hφ, (w482162 h.1 h.2.1).1 h φ hφ]

private theorem w445682 (S : T.Sub ι) : 0 ≤ T.v857391 S := ENNReal.toReal_nonneg

private theorem w076877 (h : T.v229830 S) (h' : T.v229830 S') (hB : T.v229830 B)
    (rk : T.v857391 B + T.v857391 (S ⊓ S') = T.v857391 S + T.v857391 S') (hφ : 0 ≤ φ) :
    T.rel B (T.w857491 φ (T.o.pow ι)) + T.rel (S ⊓ S') (T.w857491 φ (T.o.pow ι)) =
      T.rel S (T.w857491 φ (T.o.pow ι)) + T.rel S' (T.w857491 φ (T.o.pow ι)) := by
  have nonneg := fun X : T.Sub ι => mul_nonneg hφ (w445682 X)
  rw [w868282 h hφ, w868282 h' hφ, w868282 hB hφ, w868282 (h.v467638 h') hφ,
    ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← ENNReal.ofReal_add (nonneg _) (nonneg _), ← mul_add, rk, mul_add]

private theorem w104773 (h : T.v229830 S) (h' : T.v229830 S') (hB : T.v229830 B)
    (rk : T.v857391 B + T.v857391 (S ⊓ S') = T.v857391 S + T.v857391 S') (hφ : 0 ≤ φ) :
    T.rel (T.w247121 φ S ⊓ T.w247121 φ S') (T.w247121 φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  have split := w231834 (S := T.w247121 φ S ⊓ T.w247121 φ S') (inf_le_inf le_sup_left le_sup_left) φ
  have w391512 := T.w680505 (A := T.w247121 φ S) (B := T.w247121 φ S') le_sup_right le_sup_right
  rw [sup_idem, inf_idem, split, w247121, w247121, T.w899563, T.w899563, ← sup_sup_distrib_right, T.w899563,
    ← w076877 h h' hB rk hφ, ← add_assoc,
    ENNReal.add_left_inj (w440189 (h.v467638 h').2.1 hφ)] at w391512
  have triangle := T.w668624 B (S ⊔ S') (T.w857491 φ (T.o.pow ι))
  rw [w391512, add_comm] at triangle
  exact (ENNReal.add_le_add_iff_right (w440189 (sup_le h.2.1 h'.2.1) hφ)).1 triangle

theorem w216698 (h : T.v229830 S) (h' : T.v229830 S') (hB : T.v229830 B)
    (rk : T.v857391 B + T.v857391 (S ⊓ S') = T.v857391 S + T.v857391 S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.w247121 φ (S ⊓ S')) ≤ T.rel X (T.w247121 φ S) + T.rel X (T.w247121 φ S') + T.rel B (S ⊔ S') :=
  (T.w668624 X (T.w247121 φ S ⊓ T.w247121 φ S') _).trans
    (add_le_add (w449074 X _ _) (w104773 h h' hB rk hφ))

theorem w449810 (h' : T.v229830 S') (hB : T.v229830 B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.v857391 B - T.v857391 S')) ≤ T.rel S (T.w247121 φ S') + T.rel B (S ⊔ S') := by
  have split := w231834 le φ
  rw [w868282 hB hφ, w868282 h' hφ] at split
  rw [mul_sub, ENNReal.ofReal_sub _ (mul_nonneg hφ (w445682 S')), split,
    ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  have zero : T.rel S' (T.w247121 φ S') = 0 := T.w644840 le_sup_left
  simpa only [zero, add_zero] using w859709 B S S' (T.w247121 φ S')

end w357961.w927660
