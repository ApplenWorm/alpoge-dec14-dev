module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem w883831 {N p : ℕ} (β : SL(2, ℤ)) (w621846 : (N : ℤ) ∣ β 1 0)
    (w746267 : (p : ℤ) ∣ β 1 1) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (p * N)) :
    (p : ℤ) ∣ (β⁻¹ * γ * β) 0 1 ∧ (N : ℤ) ∣ (β⁻¹ * γ * β) 1 0 := by
  rw [Gamma0_mem] at hγ
  have hγ' : ((p * N : ℕ) : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
  have hb : ((β 1 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr w746267
  have hc : ((β 1 0 : ℤ) : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr w621846
  have w739257 : ((γ 1 0 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans ⟨N, by push_cast; ring⟩ hγ')
  have w054075 : ((γ 1 0 : ℤ) : ZMod N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans ⟨p, by push_cast; ring⟩ hγ')
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  constructor
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hb, w739257]
    ring
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hc, w054075]
    ring

end w387988
