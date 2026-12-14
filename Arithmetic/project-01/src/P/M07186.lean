module
public import P.M85616

namespace w439130.w611278.w960669.w308576

open w141474

public theorem w941983 : w219898 := by
  intro R K _ _ _ g F B _ _ _ _ π f i d w513829 hd b
  let D' : Derivation ℤ B K := d.compAlgebraMap B
  have hD : ∀ x, D' x = d (algebraMap B K x) := fun _ => rfl
  have key := congrArg D'.liftKaehlerDifferential ((π.w802952 f).expand b)
  simp only [map_smul, map_sum, Derivation.liftKaehlerDifferential_comp_D, hD,
    ← IsScalarTower.algebraMap_apply, hd, Algebra.smul_def] at key
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj), mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl] at key
  exact mul_left_cancel₀ w513829 (key.trans (mul_comm _ _))

end w439130.w611278.w960669.w308576
