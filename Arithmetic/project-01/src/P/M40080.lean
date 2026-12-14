import P.M43545
set_option autoImplicit false

open Matrix w341306

namespace w675311.B.w570065

theorem v015178 {L : Type} [Field L] (O : ValuationSubring L) {p q : ℕ} (T : Matrix (Fin p) (Fin q) L)
    (S : Matrix (Fin q) (Fin p) L) (h : T * S = 1) : ∃ (I : Fin p → Fin q) (M : Matrix (Fin p) (Fin p) L),
      M * T.submatrix id I = 1 ∧ ∀ b i, (M * T) b i ∈ O := by
  obtain ⟨J, w513829⟩ : ∃ J : Fin p → Fin q, (T.submatrix id J).det ≠ 0 := by
    have e : (T * S)ᵀ = fun j => ∑ i, S i j • Tᵀ i := by
      ext j a
      simp [mul_apply, mul_comm]
    have d : (T * S)ᵀ.det ≠ 0 := by simp [h]
    rw [e] at d
    replace d := (detRowAlternating.toMultilinearMap.map_sum fun j i => S i j • Tᵀ i).symm.trans_ne d
    obtain ⟨J, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero d
    rw [MultilinearMap.map_smul_univ] at n
    exact ⟨J, (det_transpose _).symm.trans_ne (right_ne_zero_of_smul n)⟩
  obtain ⟨I, -, w382937⟩ := Finset.exists_max_image Finset.univ (fun I => O.valuation (T.submatrix id I).det)
    ⟨J, Finset.mem_univ J⟩
  have n : (T.submatrix id I).det ≠ 0 := (map_ne_zero O.valuation).1
    ((zero_lt_iff.2 ((map_ne_zero _).2 w513829)).trans_le (w382937 J (Finset.mem_univ J))).ne'
  refine ⟨I, _, nonsing_inv_mul _ n.isUnit, fun b i => ?_⟩
  have c : (T.submatrix id I).det * ((T.submatrix id I)⁻¹ * T) b i = ((T.submatrix id I).updateCol b (Tᵀ i)).det :=
    congrFun (det_smul_inv_mulVec_eq_cramer _ (Tᵀ i) n.isUnit) b
  have u : (T.submatrix id I).updateCol b (Tᵀ i) = T.submatrix id (Function.update I b i) := by
    ext a j
    by_cases e : j = b <;> simp [updateCol_apply, e]
  obtain ⟨x, hx⟩ := (O.valuation_le_iff _ _).1 (w382937 (Function.update I b i) (Finset.mem_univ _))
  rw [u, ← hx, mul_comm] at c
  exact mul_right_cancel₀ n c ▸ x.2

theorem small (w015032 : w752521) : w848932 := fun K L _ _ _ _ _ p m P O Z τ π z D w465623 w357546 hz h => by
  obtain ⟨δ, hδ⟩ := (w015032 ℚ K).2.1 p τ w465623
  obtain ⟨I, M, e, c⟩ := v015178 O (of fun a i => algebraMap K L (D i (τ a))) (of fun i b => algebraMap K L (δ b (z i))) (by
    ext a b
    have := congrArg (algebraMap K L) (((w015032 ℚ K).2.2 K).2 P z D w357546.tb w357546.dual (δ b) (τ a))
    simpa [hδ, mul_apply, one_apply, apply_ite (algebraMap K L), eq_comm] using this)
  refine ⟨P, z, fun b i => _ * algebraMap K L (z i), M, _, fun i => ⟨w357546.tb.1.ne_zero i, (hz i).1⟩,
    fun b i => mul_mem (c b i) (hz i).2, fun D' b => ?_, (transpose_mul _ _).symm.trans ((congrArg transpose e).trans transpose_one),
    fun i J => h i (I ∘ J)⟩
  simp only [((w015032 ℚ L).2.2 K).2 P z D w357546.tb w357546.dual D' (τ _), mul_assoc, mul_apply, of_apply, Finset.mul_sum, Finset.sum_mul,
    mul_div_cancel₀ _ ((map_ne_zero (algebraMap K L)).2 (w357546.tb.1.ne_zero _))]
  exact Finset.sum_comm

theorem v761929 (w015032 : w752521) (w446746 : w141468) : w810365 := fun K _ _ O p m τ π g w628036 w465623 ⟨q, z, t, h1, h2, h3⟩ => by
  obtain ⟨δ, hδ⟩ := (w015032 ℚ K).2.1 p τ w465623
  obtain ⟨I, M, e, c⟩ := v015178 O (of t) (of fun i b => δ b (z i) / z i) (by
    ext a b
    simpa [hδ, mul_apply, one_apply, eq_comm] using h2 (δ b) a)
  obtain ⟨q', u, Ξ, w456038, w475049⟩ := w446746 K O p q p τ z (M * of t :) M w628036 (fun i => ⟨(h1 i).1, fun j => c j i⟩) fun D j => by
    simp only [h2, mul_assoc, mul_apply, of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  refine ⟨q', u, Ξ, fun j a => t a (I j), fun i => ⟨(w456038 i).1, (w456038 i).2.1, fun j => ⟨((w456038 i).2.2 j).1,
    fun x => ((w456038 i).2.2 j).2 fun l => (h1 l).2 x⟩⟩, fun D a => ?_, fun i J => h3 i (I ∘ J)⟩
  simp only [← w475049]
  have := congrFun (mulVec_mulVec (fun a => D (τ a)) ((of t).submatrix id I) M) a
  rw [mul_eq_one_comm.1 e, one_mulVec] at this
  exact this.symm

end w675311.B.w570065
