module
public import P.M09629
public import P.M52602
public import P.M03009

@[expose] public section

noncomputable section

namespace w387988.w897473

open Polynomial Finset

theorem w402525 : w859793 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  refine ⟨{
    O := w999279.v110816 Y e
    mat := w999279.w301877 Y e
    w050415 := fun j _ hf => w999279.w307070 j hf
    w678673 := fun j f => w999279.w305713 e j f
    w621610 := fun p => w999279.w816747 e p
    w187763 := fun p a b => w999279.w621386 e p a b
    w647850 := fun p => w999279.w143444 e p }, fun p a b => ?_⟩
  have hmem := w999279.w816747 (Y := Y) e p
  simp only [w233111.v915987, hmem, ↓reduceDIte]
  change w999279.w301877 Y e (w999279.w226729 Y e p) a b = _
  rw [w999279.w584851, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, w999279.w440564]
  rw [w817329, map_div₀, map_sum, map_sub, AlgHom.commutes, div_eq_inv_mul]
  congr 1
  · rw [← map_natCast (algebraMap k P.L)]
  · refine sum_congr rfl fun l _ => ?_
    rw [map_mul, AlgHom.commutes, ← map_natCast (algebraMap k P.L), aeval_algebraMap_apply_eq_algebraMap_eval]

end w387988.w897473
