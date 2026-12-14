module

public import P.M38654

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961
universe u

namespace w924590
variable {R : Type} [CommRing R] (M : w924590.{u} R) {ι : Type} [Fintype ι] {A B a b : M.tov747052.Sub ι}

theorem w911570 (h : a ≤ A) (B : M.tov747052.Sub ι) :
    M.rel A a = M.rel (A ⊔ B) (a ⊔ B) + M.rel (A ⊓ B) (a ⊓ B) := by
  have hm : a ⊔ A ⊓ B ≤ A := sup_le h inf_le_left
  have e1 : M.rel A (a ⊔ A ⊓ B) = M.rel (A ⊔ B) (a ⊔ B) := by
    rw [M.v518576 (B' := a ⊔ B) (by
      rw [inf_eq_right.2 hm, inf_comm A (a ⊔ B), sup_inf_assoc_of_le B h, inf_comm B A]),
      ← M.w899563 A (a ⊔ B), ← sup_assoc, sup_eq_left.2 h]
  have e2 : M.rel (a ⊔ A ⊓ B) a = M.rel (A ⊓ B) (a ⊓ B) := by
    rw [M.w190774]
    refine M.v518576 ?_
    rw [inf_eq_right.2 (inf_le_inf_right B h), inf_comm, ← inf_assoc, inf_eq_left.2 h]
  rw [M.rel_add le_sup_left hm, e1, e2]

theorem w680505 (h : a ≤ A) (h' : b ≤ B) :
    M.rel A a + M.rel B b = M.rel (A ⊔ B) (a ⊔ b) + M.rel (A ⊓ B) (a ⊓ b) := by
  rw [M.w911570 h B, M.w911570 h' a,
    M.rel_add (sup_le_sup_left h' a) (sup_le_sup_right h B),
    M.rel_add (inf_le_inf_left a h') (inf_le_inf_right B h),
    sup_comm B a, sup_comm b a, inf_comm B a, inf_comm b a]
  ac_rfl
end w924590

end w357961
