module

public import P.M38654

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961
universe u

namespace v747052.Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem v321964 {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V := w671133 h

theorem w016701 (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).w530411 (pow κ U) := by
  ext
  simp [v998217, w509559, Sum.forall]

theorem w485331 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (U : M.Sub Unit) : (pow κ U).v663963 t = pow ι U := by
  refine le_antisymm ?_ (w122697.mp (w458927 t U))
  rw [← w814341 (pow ι U), ← h, ← v915491]
  exact v698166 t (w122697.mp (w458927 s U))
end v747052.Sub

namespace w924590
variable {R : Type} [CommRing R] (M : w924590.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open v747052 v747052.Sub

private theorem w297463 [DecidableEq ι] (e : ι ≃ κ) : w051120 R e * w051120 R e.symm = 1 := by
  rw [w079189]
  ext i j
  simp [w051120, Matrix.one_apply, eq_comm]

theorem w398123 (e : ι ≃ κ) (U V : M.tov747052.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h := e.symm_symm ▸ w297463 (R := R) e.symm
  rw [← v836588 h U, ← v836588 h V]
  exact M.w101176 (w297463 e) _ _

private theorem w585032 (n : ℕ) (U V : M.tov747052.Sub Unit) :
    M.rel (pow (Fin n) U) (pow (Fin n) V) = n * M.rel U V := by
  induction n with
  | zero =>
    rw [M.w644840 (v186788.mpr fun x _ => v998217.mpr fun i => i.elim0)]
    simp
  | succ n ih =>
    rw [M.w398123 finSumFinEquiv, w016701, w016701, M.w004905, ih,
      ← M.w398123 finOneEquiv, w972527, w972527]
    push_cast
    ring

theorem w961527 (ι : Type) [Fintype ι] (U V : M.tov747052.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  rw [← M.w398123 (Fintype.equivFin ι), w585032]

theorem w513545 {A C : M.tov747052.Sub ι} (h : A ≤ C) (B : M.tov747052.Sub ι) :
    M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.w899563, sup_comm A, sup_assoc, sup_eq_right.mpr h, M.w899563]

theorem w025143 (A B N : M.tov747052.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have hb : B ⊓ N ≤ B := inf_le_left
  have h₁ : M.rel (A ⊔ B) (B ⊓ N ⊔ A) = M.rel B (B ⊓ N ⊔ A) := by
    rw [← M.w190774 B, sup_assoc, sup_eq_right.mpr (hb.trans le_sup_right)]
  calc M.rel (A ⊔ B) N + M.rel (A ⊓ B) N
      ≤ M.rel B (B ⊓ N ⊔ A) + M.rel A N + M.rel (B ⊓ (B ⊓ N ⊔ A)) (B ⊓ N) := by
        refine add_le_add ((M.w668624 _ (B ⊓ N ⊔ A) N).trans_eq ?_)
          ((M.w473026 (le_inf inf_le_right (inf_le_left.trans le_sup_right)) N).trans_eq
            (M.v518576 ?_))
        · rw [h₁, M.w513545 inf_le_right]
        · rw [inf_assoc, inf_inf_distrib_left]
    _ = M.rel A N + M.rel B N := by
        rw [← M.w961613 B N, ← M.w961613 B (B ⊓ N ⊔ A),
          M.rel_add (le_inf hb (le_sup_left : B ⊓ N ≤ B ⊓ N ⊔ A)) inf_le_left]
        ac_rfl

theorem w258464 (t : Matrix κ ι R) (A : M.tov747052.Sub ι) {N : M.tov747052.Sub ι}
    {N' : M.tov747052.Sub κ} (h : N.map t ≤ N') :
    M.rel (A.map t) N' + M.rel (A ⊓ v663963 t ⊥) N ≤ M.rel A N := by
  rw [← M.w961613 A N, M.w865360 t inf_le_left]
  exact add_le_add (M.w895721 _ ((v146988 t inf_le_right).trans h))
    (M.w895721 _ inf_le_right)
end w924590

end w357961
