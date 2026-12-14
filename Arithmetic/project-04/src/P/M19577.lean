module

public import P.M38654

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961
universe u

namespace v747052.Sub
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem v321964 {U V : M.Sub Unit} (h : U ≤ V) : pow ι U ≤ pow ι V :=
  fun _ hx => v998217.2 fun i => h (v998217.1 hx i)

theorem w016701 (U : M.Sub Unit) : pow (ι ⊕ κ) U = (pow ι U).w530411 (pow κ U) :=
  w998530 fun x => by simp only [v998217, w509559, Sum.forall]

theorem w485331 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (U : M.Sub Unit) :
    (pow κ U).v663963 t = pow ι U := by
  refine le_antisymm (fun x hx => ?_) (v750146.1 (w458927 t U))
  rw [← v834731 (R := R) x, ← h, w963817]
  exact w458927 s U ⟨_, hx, rfl⟩
end v747052.Sub

namespace w924590
variable {R : Type} [CommRing R] (M : w924590.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open v747052 v747052.Sub

theorem w398123 (e : ι ≃ κ) (U V : M.tov747052.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h₁ : w051120 R e.symm * (w051120 R e.symm).transpose = 1 := w619555 e.symm.injective
  have h₂ : (w051120 R e.symm).transpose * w051120 R e.symm = 1 := (Matrix.mul_eq_one_comm_of_equiv e.symm).1 h₁
  rw [← v836588 h₁ U, ← v836588 h₁ V, M.w101176 h₂]

theorem w961527 (ι : Type) [Fintype ι] (U V : M.tov747052.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => M.rel (pow ι U) (pow ι V) = Fintype.card ι * M.rel U V) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [M.w398123 e, ih, Fintype.card_congr e]
  · rw [M.w644840 (w791961 _ _).le]; simp
  · intro α _ ih
    rw [M.w398123 (Equiv.optionEquivSumPUnit.{0} α).symm, w016701, w016701, M.w004905, ih, w972527,
      w972527, Fintype.card_option, Nat.cast_succ, add_mul, one_mul]

theorem w513545 {A C : M.tov747052.Sub ι} (h : A ≤ C) (B : M.tov747052.Sub ι) : M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.w899563, sup_right_comm, sup_eq_right.2 h, M.w190774]

theorem w025143 (A B N : M.tov747052.Sub ι) :
    M.rel (A ⊔ B) N + M.rel (A ⊓ B) N ≤ M.rel A N + M.rel B N := by
  have h₁ : M.rel (A ⊔ B) N ≤ M.rel B (A ⊔ N) + M.rel A N := by
    have := M.w668624 (A ⊔ B) (A ⊔ N) N
    rwa [M.w513545 le_sup_left, M.w899563] at this
  have h₂ : M.rel B (A ⊔ N) + M.rel (A ⊓ B) N ≤ M.rel B N := by
    rw [← M.w961613 B N, M.rel_add (le_sup_right : B ⊓ N ≤ A ⊓ B ⊔ B ⊓ N) (sup_le inf_le_right inf_le_left),
      M.w899563]
    exact add_le_add (M.w895721 _ (sup_le_sup inf_le_left inf_le_right)) (M.w895721 _ inf_le_right)
  calc _ ≤ M.rel B (A ⊔ N) + M.rel A N + M.rel (A ⊓ B) N := add_le_add h₁ le_rfl
    _ = M.rel A N + (M.rel B (A ⊔ N) + M.rel (A ⊓ B) N) := by ring
    _ ≤ _ := add_le_add le_rfl h₂

theorem w258464 (t : Matrix κ ι R) (A : M.tov747052.Sub ι) {N : M.tov747052.Sub ι} {N' : M.tov747052.Sub κ}
    (h : N.map t ≤ N') : M.rel (A.map t) N' + M.rel (A ⊓ v663963 t ⊥) N ≤ M.rel A N := by
  rw [← M.w961613 A N, M.w865360 t (inf_le_left : A ⊓ N ≤ A)]
  exact add_le_add (M.w895721 _ ((v146988 t inf_le_right).trans h)) (M.w895721 _ inf_le_right)
end w924590

end w357961
