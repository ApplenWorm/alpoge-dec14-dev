import P.M61363

noncomputable section

open Matrix
open scoped ComplexOrder

namespace w439130.w772194

private theorem w411787 {N : ℕ} (v : v506607 N) : (w142498 v : ℂ) = star v ⬝ᵥ v := by
  simp only [w142498, dotProduct, Complex.ofReal_sum, Complex.ofReal_pow, Pi.star_apply, Complex.star_def,
    Complex.conj_mul']

private theorem w584610 {N : ℕ} (v : v506607 N) : 0 ≤ w142498 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem w584023 {N : ℕ} {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  refine (w584610 y).lt_of_ne fun h => hy ?_
  have : star y ⬝ᵥ y = 0 := by rw [← w411787, ← h, Complex.ofReal_zero]
  exact dotProduct_star_self_eq_zero.mp this

private theorem w242682 {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) :
    (A * C).det = ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * ∏ i, C (p i) i := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ, of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

private theorem w034039 {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) (τ : Equiv.Perm (Fin k)) :
    ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * ∏ i, C (p i) i =
      ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det *
        ((Equiv.Perm.sign τ : ℤ) * ∏ j, C (p j) (τ.symm j)) := by
  rw [← Equiv.sum_comp (Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (of fun a b => A a ((Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)) p) b)) =
      (of fun a b => A a (p b)).submatrix id τ := by
    ext a b; rfl
  have h2 : ∏ i, C ((Equiv.arrowCongr τ.symm (Equiv.refl (Fin N)) p) i) i = ∏ j, C (p j) (τ.symm j) := by
    rw [← Equiv.prod_comp τ (fun j => C (p j) (τ.symm j))]
    simp only [Equiv.symm_apply_apply]; rfl
  rw [h1, h2, det_permute']
  ring

private theorem w027514 {R : Type} [CommRing R] {k N : ℕ} (A : Matrix (Fin k) (Fin N) R)
    (C : Matrix (Fin N) (Fin k) R) :
    (k.factorial : R) * (A * C).det =
      ∑ p : Fin k → Fin N, (of fun a b => A a (p b)).det * (of fun a b => C (p a) b).det := by
  have hk : (k.factorial : R) * (A * C).det = ∑ τ : Equiv.Perm (Fin k), (A * C).det := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hk]
  rw [Finset.sum_congr rfl fun τ _ => (w242682 A C).trans (w034039 A C τ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← det_transpose, det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun τ => ?_
  simp [Equiv.Perm.inv_def]

private theorem w865041 {N k : ℕ} (B : Fin k → v506607 N) :
    (k.factorial : ℂ) * (of fun a b => star (B a) ⬝ᵥ B b).det = (w142498 (v015178 B) : ℂ) := by
  have hAC : (of fun a b => star (B a) ⬝ᵥ B b) =
      (of fun a i => star (B a i)) * (of fun i b => B b i : Matrix (Fin N) (Fin k) ℂ) := by
    ext a b; simp [mul_apply, dotProduct]
  rw [hAC, w027514]
  unfold w142498
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (of fun a b => (of fun a i => star (B a i) : Matrix (Fin k) (Fin N) ℂ) a (p b)).det =
      starRingEnd ℂ (v015178 B p) := by
    rw [v015178, RingHom.map_det]; rfl
  have h2 : (of fun a b => (of fun i b => B b i : Matrix (Fin N) (Fin k) ℂ) (p a) b).det = v015178 B p := by
    rw [v015178, ← det_transpose]; rfl
  rw [h1, h2, Complex.conj_mul']

private theorem w748227 {N k : ℕ} (B : Fin k → v506607 N) :
    (k.factorial : ℝ) * v376252 B = w142498 (v015178 B) := by
  have h := congrArg Complex.re (w865041 B)
  simpa [v376252] using h

private theorem w871713 {N k : ℕ} (B : Fin k → v506607 N) : 0 < v376252 B ↔ LinearIndependent ℂ B := by
  classical
  set G := (of fun a b => star (B a) ⬝ᵥ B b : Matrix (Fin k) (Fin k) ℂ) with hG
  have hnn : 0 ≤ v376252 B := by
    have h := w748227 B
    have : 0 ≤ w142498 (v015178 B) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← h] at this
    exact nonneg_of_mul_nonneg_right this (by exact_mod_cast Nat.factorial_pos k)
  have w557112 : G.det = (v376252 B : ℂ) := by
    have h1 := w865041 B
    rw [← w748227 B] at h1
    have w713276 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    apply mul_left_cancel₀ w713276
    rw [h1]; push_cast; ring
  have w156420 : Matrix.gram ℂ (fun a => (WithLp.toLp 2 (B a) : EuclideanSpace ℂ (Fin N))) = G := by
    ext a b
    simp [hG, PiLp.inner_apply, dotProduct, mul_comm]
  rw [hnn.lt_iff_ne', ← Complex.ofReal_ne_zero, ← w557112, ← w156420,
    Matrix.det_gram_ne_zero_iff_linearIndependent]
  constructor
  · intro h
    exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).symm.toLinearMap h
  · intro h
    exact LinearIndependent.of_comp (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap h

private theorem w757633 {N k : ℕ} (B : Fin k → v506607 N) (M : Matrix (Fin k) (Fin k) ℂ) :
    v376252 (fun a => ∑ b, M a b • B b) = ‖M.det‖ ^ 2 * v376252 B := by
  have w841431 : (of fun a b => star (∑ c, M a c • B c) ⬝ᵥ ∑ d, M b d • B d : Matrix (Fin k) (Fin k) ℂ) =
      M.map (starRingEnd ℂ) * (of fun a b => star (B a) ⬝ᵥ B b) * Mᵀ := by
    ext a b
    simp only [of_apply, star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, mul_apply, map_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [Complex.star_def]
    ring
  unfold v376252
  rw [w841431, det_mul, det_mul, det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    mul_comm _ M.det, ← mul_assoc, mul_comm M.det, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]

private theorem w786145 {N k : ℕ} (y : v506607 N) (hy : y ≠ 0) (V : Fin k → v506607 N) :
    v376252 (Fin.cons y V : Fin (k + 1) → v506607 N) =
      w142498 y * v376252 (fun j => V j - (star y ⬝ᵥ V j / (w142498 y : ℂ)) • y) := by
  set c : Fin k → ℂ := fun j => star y ⬝ᵥ V j / (w142498 y : ℂ) with hc
  set W : Fin k → v506607 N := fun j => V j - c j • y with hW
  have hny : (w142498 y : ℂ) ≠ 0 := by
    rw [w411787]
    intro h
    exact hy (dotProduct_star_self_eq_zero.mp h)
  set M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    of fun a b => (if a = b then 1 else 0) - (if b = 0 then (Fin.cons 0 c : Fin (k + 1) → ℂ) a else 0) with hM
  have hMdet : M.det = 1 := by
    rw [det_of_isLowerTriangular M ?_]
    · refine Finset.prod_eq_one fun i _ => ?_
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [hM]
    · intro i j hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij (Fin.not_lt_zero _)
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      simp [hM, hj, ne_of_lt hij']
  have w860498 : (fun a => ∑ b, M a b • (Fin.cons y V : Fin (k + 1) → v506607 N) b) = Fin.cons y W := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [Fin.sum_univ_succ]
      simp [hM, Fin.succ_ne_zero]
      exact Finset.sum_eq_zero fun x _ => by simp [(Fin.succ_ne_zero x).symm]
    · rw [Fin.sum_univ_succ]
      simp only [hM, of_apply, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ite_false, ite_true,
        Fin.succ_inj, sub_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, hW]
      simp [sub_eq_add_neg, add_comm]
  have h1 := w757633 (Fin.cons y V : Fin (k + 1) → v506607 N) M
  rw [w860498, hMdet, norm_one, one_pow, one_mul] at h1
  rw [← h1]
  unfold v376252
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  have hz : ∀ j : Fin k, star y ⬝ᵥ W j = 0 := by
    intro j
    simp only [hW, hc, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← w411787]
    field_simp
    ring
  simp only [of_apply, Fin.cons_zero, Fin.cons_succ, hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul, ← w411787, Fin.succAbove_zero]
  rw [Complex.re_ofReal_mul]
  rfl

private theorem w577297 {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / k) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ)) z (fun _ _ => zero_le_one)
    (by simp; exact_mod_cast hk) (fun i _ => hz i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    one_mul] at h
  have hp : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ => hz i
  calc ∏ i, z i = ((∏ i, z i) ^ ((k : ℝ)⁻¹)) ^ k := (Real.rpow_inv_natCast_pow hp hk.ne').symm
    _ ≤ ((∑ i, z i) / k) ^ k := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h k

private theorem w409937 {N k : ℕ} (W : Fin k → v506607 N) :
    v376252 W ≤ ((∑ j, w142498 (W j)) / k) ^ k := by
  set G : Matrix (Fin k) (Fin k) ℂ := of fun a b => star (W a) ⬝ᵥ W b with hG
  have hG' : G = Matrix.gram ℂ (fun a => WithLp.toLp 2 (W a) : Fin k → EuclideanSpace ℂ (Fin N)) := by
    ext a b
    simp [hG, Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have w790116 : G.PosSemidef := hG' ▸ Matrix.posSemidef_gram ℂ _
  have h2 : G.trace = ∑ j, (w142498 (W j) : ℂ) := by simp [Matrix.trace, hG, w411787]
  have w592256 : ∑ j, w142498 (W j) = ∑ i, w790116.isHermitian.eigenvalues i := by
    have := congrArg Complex.re (h2.symm.trans w790116.isHermitian.trace_eq_sum_eigenvalues)
    simpa using this
  have w557112 : v376252 W = ∏ i, w790116.isHermitian.eigenvalues i := by
    show G.det.re = _
    rw [w790116.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    exact Complex.ofReal_re _
  rw [w557112, w592256]
  exact w577297 _ w790116.eigenvalues_nonneg

private theorem w467940 {N : ℕ} (y : v506607 N) (hy : y ≠ 0) (V : v506607 N) :
    w142498 (V - (star y ⬝ᵥ V / (w142498 y : ℂ)) • y) = w142498 y * w189011 y V := by
  have hn : (w142498 y : ℂ) ≠ 0 := by exact_mod_cast (w584023 hy).ne'
  have hconj : star (star y ⬝ᵥ V) = star V ⬝ᵥ y := by
    simp [dotProduct, mul_comm]
  have hnorm : ((‖star y ⬝ᵥ V‖ ^ 2 : ℝ) : ℂ) = (star V ⬝ᵥ y) * (star y ⬝ᵥ V) := by
    rw [← hconj, Complex.ofReal_pow, Complex.star_def]; exact (Complex.conj_mul' _).symm
  apply Complex.ofReal_injective
  rw [w411787 (V - _)]
  simp only [w189011, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, hnorm]
  simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    star_div₀, hconj, Complex.star_def, Complex.conj_ofReal, ← w411787]
  field_simp
  ring

private theorem w614763 (hL : w566298) {N : ℕ} (y : v506607 N) (hy : y ≠ 0) (V : v506607 N) :
    w292380 (fun z => Real.log (w142498 z)) y V = w189011 y V := by
  have hpos := w584023 hy
  have w654061 : ContDiffAt ℝ 2 (w142498 : v506607 N → ℝ) y := by
    have : ContDiff ℝ 2 (w142498 : v506607 N → ℝ) :=
      ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    exact this.contDiffAt
  have w463900 : ContDiffAt ℝ 2 Real.log (w142498 y) := Real.contDiffAt_log.mpr hpos.ne'
  have h := hL.2.2.1 (v506607 N) Real.log w142498 y V w654061 w463900
  have hd : deriv (deriv Real.log) (w142498 y) = -(w142498 y ^ 2)⁻¹ := by
    rw [Real.deriv_log', deriv_inv]
  change w292380 (Real.log ∘ w142498) y V = _
  rw [h, hd, Real.deriv_log, (hL.2.2.2 N y V).1, (hL.2.2.2 N y V).2, w189011]
  field_simp
  ring

private theorem w099479 {N : ℕ} (y V : v506607 N) : 0 ≤ w189011 y V := by
  by_cases hy : y = 0
  · simp [w189011, hy, w142498]
  have h := w467940 y hy V
  have := w584610 (V - (star y ⬝ᵥ V / (w142498 y : ℂ)) • y)
  exact nonneg_of_mul_nonneg_right (h ▸ this) (w584023 hy)

private theorem w076787 {N : ℕ} (y : v506607 N) (hy : y ≠ 0) (V : v506607 N) :
    w189011 y V ≤ w142498 V / w142498 y := by
  have h := w584023 hy
  rw [w189011, div_le_div_iff₀ (by positivity) h]
  nlinarith [sq_nonneg ‖star y ⬝ᵥ V‖, w584610 V]

private theorem w103414 {N : ℕ} (y : v506607 N) (hy : y ≠ 0) (V : v506607 N) (c a : ℂ) (hc : c ≠ 0) :
    w189011 (c • y) (c • V + a • y) = w189011 y V := by
  have hny : (w142498 y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (w584023 hy).ne'
  have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj : (starRingEnd ℂ) (star y ⬝ᵥ V) = star V ⬝ᵥ y := by
    simp [dotProduct, map_sum, mul_comm]
  apply Complex.ofReal_injective
  simp only [w189011]
  push_cast
  simp only [w411787, ← Complex.ofReal_pow, hsq]
  simp only [star_add, star_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, map_add, map_mul, Complex.star_def, Complex.conj_conj, hconj]
  rw [← w411787] at *
  rw [Complex.conj_ofReal]
  have hc' : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero _).mpr hc
  field_simp
  ring

theorem w426443 : w579643 := by
  intro hL N k
  refine ⟨fun B => ⟨w748227 B, w871713 B, w757633 B⟩, fun y hy => ⟨fun V => ?_,
    fun V => ⟨w614763 hL y hy V, w099479 y V, w076787 y hy V,
      fun c a hc => w103414 y hy V c a hc⟩⟩⟩
  have hy0 : 0 < w142498 y := w584023 hy
  rw [w786145 y hy V]
  calc w142498 y * v376252 (fun j => V j - (star y ⬝ᵥ V j / (w142498 y : ℂ)) • y)
      ≤ w142498 y * ((∑ j, w142498 (V j - (star y ⬝ᵥ V j / (w142498 y : ℂ)) • y)) / k) ^ k :=
        mul_le_mul_of_nonneg_left (w409937 _) hy0.le
    _ = w142498 y ^ (k + 1) * ((∑ j, w189011 y (V j)) / k) ^ k := by
        simp_rw [w467940 y hy, ← Finset.mul_sum, mul_div_assoc, mul_pow, pow_succ]
        ring

end w439130.w772194
