module
public import P.M07793

@[expose] public section

noncomputable section

namespace w439130.w165611

open Matrix

namespace w419956

variable {F : Type} [Field F]

def w928602 (a b c : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F :=
  !![v095923 a b * c 0, v095923 b c * a 0; v095923 a b * c 1, v095923 b c * a 1]

theorem w907872 (a b c : Fin 2 → F) :
    (w928602 a b c).det = -(v095923 a b * v095923 b c * v095923 a c) := by
  simp only [w928602, Matrix.det_fin_two_of, v095923]
  ring

theorem w780229 (a b c : Fin 2 → F) :
    w928602 a b c *ᵥ ![1, 0] = v095923 a b • c := by
  ext i
  fin_cases i <;> simp [w928602, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem w746162 (a b c : Fin 2 → F) :
    w928602 a b c *ᵥ ![0, 1] = v095923 b c • a := by
  ext i
  fin_cases i <;> simp [w928602, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem w650747 (a b c : Fin 2 → F) :
    w928602 a b c *ᵥ ![1, 1] = v095923 a c • b := by
  ext i
  fin_cases i <;> simp [w928602, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v095923] <;> ring

theorem w350576 (P : GL (Fin 2) F) (v : Fin 2 → F) :
    ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ ((P : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

end w419956

open w419956 in
theorem w110402 : w419956 := by
  intro w272167 w664007 w946861 F _ δ f a b c ha hb hc hab hac hbc
  have w557112 : (w928602 a b c).det ≠ 0 := by
    rw [w907872]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hab hbc) hac)
  set P : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero (w928602 a b c) w557112
  have w081837 : (P : Matrix (Fin 2) (Fin 2) F) = w928602 a b c := rfl
  obtain ⟨g, hg⟩ := w272167 F δ f P⁻¹
  have key : ∀ (v x : Fin 2 → F) (s : F), s ≠ 0 → w928602 a b c *ᵥ v = s • x → f.w504043 x →
      g.w504043 v := by
    intro v x s hs w573381 hx
    have h := (w664007 F δ f g P⁻¹ hg (s • x)).2 ((w946861 F δ f s x hs).2 hx)
    rwa [← w573381, ← w081837, w350576] at h
  exact ⟨g, P⁻¹, hg, key _ a _ hbc (w746162 a b c) ha,
    key _ b _ hac (w650747 a b c) hb, key _ c _ hab (w780229 a b c) hc⟩

end w439130.w165611
