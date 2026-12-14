module
public import P.M82107

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

private lemma w659784 (a : Fin 2 → ZMod p) : p • a = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma w520069 (a : Fin 2 → ZMod p) :
    a = ∑ j, (a j).val • (Pi.single j 1 : Fin 2 → ZMod p) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, nsmul_one,
    ZMod.natCast_zmod_val, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma w748210 (h₂ : w831277 W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point) (j : Fin 2) :
    e₂ ((w496457 e₁ e₂ f).mulVec (Pi.single j 1)) = f (e₁ (Pi.single j 1)) := by
  have hp : p • f (e₁ (Pi.single j 1)) = 0 := by
    rw [← map_nsmul, ← map_nsmul, w659784, map_zero, map_zero]
  have h : ∃ b, e₂ b = f (e₁ (Pi.single j 1)) := h₂.2 _ hp
  have hcol : (w496457 e₁ e₂ f).mulVec (Pi.single j 1) = Classical.choose h := by
    funext i
    simp [Matrix.mulVec_single, w496457, h]
  rw [hcol, Classical.choose_spec h]

private lemma w002937 (h₂ : w831277 W₂ p e₂)
    {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ a, e₂ (M.mulVec a) = e₂ (N.mulVec a)) :
    M = N := by
  ext i j
  have := congrFun (h₂.1 (h (Pi.single j 1))) i
  simpa [Matrix.mulVec_single] using this

theorem w374017 (h₂ : w831277 W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point)
    (a : Fin 2 → ZMod p) : e₂ ((w496457 e₁ e₂ f).mulVec a) = f (e₁ a) := by
  rw [w520069 a, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, map_sum, map_nsmul, w748210 h₂]

theorem w516426 (h₂ : w831277 W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point) :
    w496457 e₁ e₂ f = 0 ↔ ∀ a, f (e₁ a) = 0 := by
  constructor
  · intro h a
    rw [← w374017 h₂, h, Matrix.zero_mulVec, map_zero]
  · intro h
    refine w002937 h₂ fun a => ?_
    rw [w374017 h₂, h, Matrix.zero_mulVec, map_zero]

theorem w363627 {W₃ : WeierstrassCurve ℂ}
    {e₃ : (Fin 2 → ZMod p) →+ W₃.toAffine.Point}
    (h₂ : w831277 W₂ p e₂) (h₃ : w831277 W₃ p e₃)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point)
    (f' : W₂.toAffine.Point →+ W₃.toAffine.Point) :
    w496457 e₁ e₃ (f'.comp f) = w496457 e₂ e₃ f' * w496457 e₁ e₂ f := by
  refine w002937 h₃ fun a => ?_
  rw [← Matrix.mulVec_mulVec, w374017 h₃, w374017 h₃,
    w374017 h₂, AddMonoidHom.comp_apply]

end w387988
