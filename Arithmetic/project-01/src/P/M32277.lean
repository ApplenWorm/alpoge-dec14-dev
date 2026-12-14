import P.M21129
set_option autoImplicit false

namespace w675311.w776185.w468464
open Filter Topology Set MvPolynomial w341306 Module
open scoped ComplexOrder

variable {N k n d : ℕ}

theorem v449007 (P : w704041 N) (z : E N) : DifferentiableAt ℂ (fun z : E N => eval z P) z ∧
    ∀ w, fderiv ℂ (fun z : E N => eval z P) z w = ∑ i, eval z (pderiv i P) * w i := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact ⟨hp.1.add hq.1, fun w => by rw [fderiv_fun_add hp.1 hq.1, add_apply, hp.2, hq.2]⟩
  | mul_X p i hp =>
    have h := hp.1.hasFDerivAt.mul (hasFDerivAt_apply (𝕜 := ℂ) i z)
    simp only [map_mul, eval_X]
    refine ⟨h.differentiableAt, fun w => (DFunLike.congr_fun h.fderiv w).trans ?_⟩
    simp [hp.2, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (eval z)]

theorem w464246 {U : Set (E k)} (o : IsOpen U) {f : E k → w704041 N} (h : w577132 U f) (hd : ∀ y ∈ U, (f y).IsHomogeneous d)
    (q : E N × E k) (m : q.2 ∈ U) : AnalyticAt ℂ (fun q : E N × E k => eval q.1 (f q.2)) q := by
  refine AnalyticAt.congr (f := fun q : E N × E k => ∑ α ∈ w276638 N d, (f q.2).coeff α * ∏ i, q.1 i ^ α i)
    (Finset.analyticAt_fun_sum _ fun α _ => ((h α _ m).comp analyticAt_snd).mul (Finset.analyticAt_fun_prod _ fun i _ =>
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i).analyticAt _).comp analyticAt_fst).pow _)) ?_
  filter_upwards [(continuous_snd.tendsto q).eventually (o.mem_nhds m)] with r a
  rw [eval_eq']
  refine (Finset.sum_subset (fun α b => ?_) fun α _ b => by rw [notMem_support_iff.1 b, zero_mul]).symm
  have : (Finsupp.weight fun _ => 1) α = d := hd _ a (mem_support_iff.1 b)
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at this
  exact Finset.mem_finsuppAntidiag.2 ⟨this, Finset.subset_univ _⟩

theorem v363833 {P : w704041 N} (h : P.IsHomogeneous d) {z : E N} (z0 : eval z P = 0) : ∑ i, eval z (pderiv i P) * z i = 0 := by
  have := congrArg (eval z) h.sum_X_mul_pderiv
  simpa [z0, mul_comm] using this

noncomputable def w087324 (l : E N) : E N →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  ⟨⟨w530770 l, fun _ _ => dotProduct_add _ _ _⟩, fun a w => dotProduct_smul a (star l) w⟩

theorem w991100 {x : E N} (h : x ≠ 0) : w530770 x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)

theorem v957874 {c : ℕ} (hc : c + (n + 1) = N) (M : Matrix (Fin c) (Fin N) ℂ) (κ : Fin c → Fin N) (h : (M.submatrix id κ).det ≠ 0)
    {x : E N} (x0 : x ≠ 0) (hx : M.mulVec x = 0) : ∃ (l : E N) (L : E N →L[ℂ] E n) (T : E N ≃L[ℂ] E c × ℂ × E n),
      w530770 l x = 1 ∧ ∀ w, T w = (M.mulVec w, w530770 l w, L w) := by
  obtain ⟨l, hl⟩ : ∃ l, w530770 l x = 1 := ⟨star (w530770 x x)⁻¹ • x, by
    rw [w530770, star_smul, star_star, smul_dotProduct]
    exact inv_mul_cancel₀ (w991100 x0)⟩
  let A : E N →ₗ[ℂ] E c × ℂ := M.mulVecLin.prod (w087324 l).toLinearMap
  have w592866 : LinearMap.range A = ⊤ := LinearMap.range_eq_top.2 fun ⟨b, a⟩ => by
    obtain ⟨v, w573381⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit) b
    have e : M.mulVec (∑ j, v j • Pi.single (κ j) 1) = b := by
      rw [← w573381, Matrix.mulVec_sum]
      ext i
      simp only [Matrix.mulVec_smul, Matrix.mulVec_single_one, Finset.sum_apply]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    refine ⟨∑ j, v j • Pi.single (κ j) 1 + (a - w530770 l (∑ j, v j • Pi.single (κ j) 1)) • x, ?_⟩
    rw [map_add, map_smul]
    change (M.mulVec _, w530770 l _) + _ • (M.mulVec x, w530770 l x) = _
    rw [e, hx, hl]
    simp
  have w614456 : finrank ℂ (LinearMap.ker A) = finrank ℂ (E n) := by
    have := A.finrank_range_add_finrank_ker
    rw [w592866] at this
    simp at this ⊢
    omega
  let e := LinearEquiv.ofFinrankEq _ _ w614456
  obtain ⟨L, hL⟩ := LinearMap.exists_extend e.toLinearMap
  let T : E N →ₗ[ℂ] E c × ℂ × E n := M.mulVecLin.prod ((w087324 l).toLinearMap.prod L)
  have w842588 : Function.Injective T := (injective_iff_map_eq_zero _).2 fun w z => by
    have m : w ∈ LinearMap.ker A := Prod.ext (congrArg (·.1) z) (congrArg (·.2.1) z)
    exact congrArg Subtype.val (e.map_eq_zero_iff.1 ((DFunLike.congr_fun hL ⟨w, m⟩).symm.trans (congrArg (·.2.2) z)))
  exact ⟨l, LinearMap.toContinuousLinearMap L, (T.linearEquivOfInjective w842588 (by simp; omega)).toContinuousLinearEquiv, hl,
    fun _ => rfl⟩

end w675311.w776185.w468464
