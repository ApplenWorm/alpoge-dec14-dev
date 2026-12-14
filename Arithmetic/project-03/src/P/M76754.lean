module
public import P.M06901

public section

namespace w439130.w611278.w141474

open w439130.v587466

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {y : ι → K}

private theorem w885055 (P : w126505 B ν g y) (E E' : Fin g → ν) (j : Fin g)
    (v : Fin g → K) :
    algebraMap B K (P.minor E) * ∑ k, P.w810337 E' j k * v k =
      ∑ i, algebraMap B K (P.minor (Function.update E' j (E i))) *
        ∑ k, P.w810337 E i k * v k := by
  calc algebraMap B K (P.minor E) * ∑ k, P.w810337 E' j k * v k
      = ∑ k, P.w810337 E' j k * (algebraMap B K (P.minor E) • v) k := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ i, (∑ k, P.w810337 E i k * v k) * ∑ k, P.w810337 E' j k * P.w526046 (E i) k := by
        rw [P.w666782]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [P.w982166, mul_comm]

private theorem w365703 (P : w126505 B ν g y) (E : Fin g → ν) (i k : Fin g) :
    P.w810337 E i k = P.volume * (Matrix.of fun i j => P.w526046 (E i) j).adjugate k i := by
  rw [Matrix.adjugate_apply]
  rfl

theorem w633892 : w278623 := by
  intro B K ι ν _ _ _ g y P hinj
  refine ⟨fun E E' j f => ?_, fun E E' j e => hinj ?_, fun E i j => hinj ?_, fun E E' => hinj ?_⟩
  · have hf : ∀ E i, P.field E i f = ∑ k, P.w810337 E i k * P.deriv k f := fun E i => by
      rw [P.w701315, P.w292573]
    simpa only [hf] using w885055 P E E' j fun k => P.deriv k f
  · simpa only [map_mul, map_sum, P.w982166] using
      w885055 P E E' j (P.w526046 e)
  · split_ifs with h
    · rw [h, Function.update_eq_self]
    · rw [map_zero, P.w171474]
      refine mul_eq_zero_of_right _ (Matrix.det_zero_of_row_eq h ?_)
      ext k
      simp [Function.update_of_ne h, Function.update_self]
  · rcases g with _ | n
    · simp [Subsingleton.elim E E']
    set A := Matrix.of fun i j => P.w526046 (E i) j
    set A' := Matrix.of fun i j => P.w526046 (E' i) j
    have hM : (algebraMap B K).mapMatrix (Matrix.of fun b i => P.minor (Function.update E' b (E i)))
        = (P.volume • A'.adjugate.transpose) * A.transpose := by
      ext b i
      simp [Matrix.mul_apply, ← P.w982166, w365703, A, A',
        mul_assoc]
    simp only [map_mul, map_pow, RingHom.map_det, hM, Matrix.det_mul, Matrix.det_smul,
      Matrix.det_transpose, Matrix.det_adjugate, Fintype.card_fin, P.w171474]
    simp only [A, A', Nat.add_sub_cancel]
    ring

end w439130.w611278.w141474
