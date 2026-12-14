import P.M24180
import P.M17923

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

namespace w750358

abbrev w209440 (F : Type) [Field F] [NumberField F] : Type := Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)

variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (w209440 F) ℤ (𝓞 F × 𝓞 F))

open Classical in
def w123174 (ι : Type) : Matrix (ι × w209440 F) ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) ℤ :=
  Matrix.of fun k x =>
    Sum.elim (fun j => if k.1 = j.1 then e.repr (ω j.2, 0) k.2 else 0)
      (fun j => if k.1 = j.1 then e.repr (0, ω j.2) k.2 else 0) x

open Classical in
def w777443 (ι : Type) : Matrix ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F))) (ι × w209440 F) ℤ :=
  Matrix.of fun x k =>
    Sum.elim (fun j => if j.1 = k.1 then ω.repr (e k.2).1 j.2 else 0)
      (fun j => if j.1 = k.1 then ω.repr (e k.2).2 j.2 else 0) x

def w544267 {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix (κ × w209440 F) (ι × w209440 F) ℤ :=
  Matrix.of fun k i => e.repr (t k.1 i.1 • e i.2) k.2

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem w600440 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).1 q * e.repr v p = ω.repr v.1 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.fst_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_fst, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem w471550 (v : 𝓞 F × 𝓞 F) (q : Fin (finrank ℚ F)) :
    ∑ p, ω.repr (e p).2 q * e.repr v p = ω.repr v.2 q := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Prod.snd_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Prod.smul_snd, map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem w779577 (x : 𝓞 F) (p : w209440 F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr x r = e.repr (x, 0) p := by
  have hx : ((x, 0) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((ω r, 0) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem w758434 (x : 𝓞 F) (p : w209440 F) :
    ∑ r, e.repr (0, ω r) p * ω.repr x r = e.repr (0, x) p := by
  have hx : ((0, x) : 𝓞 F × 𝓞 F) = ∑ r, ω.repr x r • ((0, ω r) : 𝓞 F × 𝓞 F) := by
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      ω.sum_repr]
  rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

private theorem w062949 (v : 𝓞 F × 𝓞 F) (p : w209440 F) :
    ∑ r, e.repr (ω r, 0) p * ω.repr v.1 r + ∑ r, e.repr (0, ω r) p * ω.repr v.2 r = e.repr v p := by
  rw [w779577, w758434, ← Finsupp.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem w529390 (c : 𝓞 F) (v : 𝓞 F × 𝓞 F) (p : w209440 F) :
    ∑ p', e.repr (c • e p') p * e.repr v p' = e.repr (c • v) p := by
  conv_rhs => rw [← e.sum_repr v]
  rw [Finset.smul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [smul_comm c (e.repr v p') (e p'), map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem w157135 [DecidableEq ι] : w777443 ω e ι * w123174 ω e ι = 1 := by
  ext (⟨i, q⟩ | ⟨i, q⟩) (⟨j, r⟩ | ⟨j, r⟩) <;>
    simp [Matrix.mul_apply, w123174, w777443, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite,
      w600440, w471550, Finsupp.single_apply, ite_and, @eq_comm _ q r, -Fintype.sum_sum_type]

theorem w992837 [DecidableEq ι] : w123174 ω e ι * w777443 ω e ι = 1 := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [w123174, w777443, Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite, ite_add_ite,
    w062949, Finsupp.single_apply, ite_and, @eq_comm _ p' p, -Fintype.sum_sum_type]

theorem w018291 (t : Matrix κ ι (𝓞 F)) :
    w123174 ω e κ * Matrix.fromBlocks (v110816 ω t) 0 0 (v110816 ω t) = w544267 e t * w123174 ω e ι := by
  classical
  ext ⟨k, p⟩ (⟨i, q⟩ | ⟨i, q⟩) <;> rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simp [w123174, w544267, v110816, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul,
      ite_mul, mul_ite, w779577, w758434, w529390, -Fintype.sum_sum_type]

omit [Fintype ι] [Fintype κ] in
theorem w255576 (t : Matrix κ ι ℤ) : v110816 ω (w837720 (𝓞 F) t) = w499643 (Fin (finrank ℚ F)) t := by
  ext k i
  simp only [v110816, w837720, w499643, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← zsmul_eq_mul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

omit [Fintype ι] [Fintype κ] in
theorem w961837 (t : Matrix κ ι ℤ) : w544267 e (w837720 (𝓞 F) t) = w499643 (w209440 F) t := by
  ext k i
  simp only [w544267, w837720, w499643, Matrix.of_apply, Matrix.map_apply]
  rw [Int.cast_smul_eq_zsmul, map_zsmul, Basis.repr_self]
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs <;> simp_all

theorem w984915 {g : Matrix κ ι (𝓞 F)} (hg : Function.Injective g.mulVec) :
    Function.Injective (w544267 e g).mulVec := by
  classical
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  have hfac : w544267 e g = w123174 ω e κ * Matrix.fromBlocks (v110816 ω g) 0 0 (v110816 ω g) *
      w777443 ω e ι := by
    rw [w018291, Matrix.mul_assoc, w992837, Matrix.mul_one]
  have hR : Function.Injective (v110816 ω g).mulVec := w835620.w626146 ω hg
  have hB : Function.Injective (Matrix.fromBlocks (v110816 ω g) 0 0 (v110816 ω g)).mulVec := by
    intro v w h
    rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
    have h₁ := hR (by simpa using congrArg (· ∘ Sum.inl) h)
    have h₂ := hR (by simpa using congrArg (· ∘ Sum.inr) h)
    funext x
    rcases x with x | x
    · exact congrFun h₁ x
    · exact congrFun h₂ x
  have hC : Function.Injective (w123174 ω e κ).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, w157135] using congrArg (w777443 ω e κ).mulVec h
  have hC' : Function.Injective (w777443 ω e ι).mulVec := fun v w h => by
    simpa [Matrix.mulVec_mulVec, w992837] using congrArg (w123174 ω e ι).mulVec h
  intro v w h
  rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
  exact hC' (hB (hC h))

omit [Fintype ι] [Fintype κ] in
theorem w338589 (he : w814285 e) (t : Matrix κ ι (𝓞 F)) (k : κ × w209440 F) (i : ι × w209440 F) :
    |(w544267 e t k i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (t k.1 i.1 : F) :=
  he _ _ _

end w750358

end w439130.w906888
