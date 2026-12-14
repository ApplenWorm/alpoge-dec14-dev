module

public import P.M09312
public import P.M35296

@[expose] public section

open scoped ENNReal

noncomputable section

namespace w357961.w927660
open v556251 v517067

variable {T : v556251} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem w479343 (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel S (T.w247121 φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (w440189 ho hφ) (T.w895721 S le_sup_right)

theorem w713315 (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.w247121 φ Z) ≤ T.rel X (T.w247121 φ Y) + T.rel Y (T.w247121 φ Z) :=
  (T.w668624 X (T.w247121 φ Y) _).trans_eq <| by
    rw [show T.w247121 φ Y = _ ⊔ Y from sup_comm Y _, T.w513545 (C := T.w247121 φ Z) le_sup_right]

theorem w859709 (B S S' X : T.Sub ι) :
    T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') :=
  ((T.w668624 B (S ⊔ S') X).trans (add_le_add le_rfl
    (le_self_add.trans (T.w025143 S S' X)))).trans_eq (add_comm _ _)

private theorem w449074 (X Y Y' : T.Sub ι) :
    T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' :=
  (T.w668624 X (X ⊓ Y) _).trans
    (add_le_add (T.w961613 X Y).le (inf_comm Y Y' ▸ T.w800780 X Y' Y))

private theorem w868282 (h : T.v229830 S) (hφ : 0 ≤ φ) :
    T.rel S (T.w857491 φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.v857391 S) :=
  (w158477 h hφ).trans (w407204 h hφ)

private theorem w153770 (hφ : 0 ≤ φ) (S : T.Sub ι) : 0 ≤ φ * T.v857391 S :=
  mul_nonneg hφ ENNReal.toReal_nonneg

private theorem w104773 (h : T.v229830 S) (h' : T.v229830 S') (hB : T.v229830 B)
    (rk : T.v857391 B + T.v857391 (S ⊓ S') = T.v857391 S + T.v857391 S') (hφ : 0 ≤ φ) :
    T.rel (T.w247121 φ S ⊓ T.w247121 φ S') (T.w247121 φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  unfold v556251.w247121
  have hW := T.rel_add (le_sup_right : T.w857491 φ (T.o.pow ι) ≤ S ⊓ S' ⊔ _)
    (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _))
  have hm := T.w680505 (le_sup_right : T.w857491 φ (T.o.pow ι) ≤ S ⊔ _)
    (le_sup_right : T.w857491 φ (T.o.pow ι) ≤ S' ⊔ _)
  rw [T.w899563, T.w899563, sup_idem, inf_idem, ← sup_sup_distrib_right,
    T.w899563, hW, T.w899563] at hm
  refine (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2
    ⟨w440189 (sup_le h.2.1 h'.2.1) hφ, w440189 (h.v467638 h').2.1 hφ⟩)).1 ?_
  rw [add_left_comm, ← hm, w868282 h hφ, w868282 h' hφ,
    ← ENNReal.ofReal_add (w153770 hφ _) (w153770 hφ _), ← mul_add, ← rk, mul_add,
    ENNReal.ofReal_add (w153770 hφ _) (w153770 hφ _), ← w868282 hB hφ,
    ← w868282 (h.v467638 h') hφ]
  exact (add_le_add (T.w668624 B (S ⊔ S') _) le_rfl).trans_eq (add_assoc _ _ _)

theorem w216698 (h : T.v229830 S) (h' : T.v229830 S') (hB : T.v229830 B)
    (rk : T.v857391 B + T.v857391 (S ⊓ S') = T.v857391 S + T.v857391 S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.w247121 φ (S ⊓ S')) ≤
      T.rel X (T.w247121 φ S) + T.rel X (T.w247121 φ S') + T.rel B (S ⊔ S') :=
  (T.w668624 X (T.w247121 φ S ⊓ T.w247121 φ S') _).trans
    (add_le_add (w449074 _ _ _) (w104773 h h' hB rk hφ))

theorem w449810 (h' : T.v229830 S') (hB : T.v229830 B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.v857391 B - T.v857391 S')) ≤ T.rel S (T.w247121 φ S') + T.rel B (S ⊔ S') := by
  have e := w231834 le φ
  rw [w868282 hB hφ, w868282 h' hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (w153770 hφ _), tsub_le_iff_right, e]
  refine add_le_add ((T.w668624 B (S ⊔ S') _).trans_eq ?_) le_rfl
  rw [sup_comm S S', T.w513545 (C := T.w247121 φ S') le_sup_left, add_comm]

end w357961.w927660
