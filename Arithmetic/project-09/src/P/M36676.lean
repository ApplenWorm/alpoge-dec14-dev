import P.M56032

noncomputable section

open MvPolynomial Filter Topology

namespace w439130.w772194.w967689

open w439130.w772194

variable {n N : ℕ}

theorem w538091 (G : MvPolynomial (Fin N) ℂ) (y : v506607 N) :
    HasFDerivAt (fun z : v506607 N => eval z G)
      (∑ i, eval y (pderiv i G) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := by
  induction G using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a y
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext z
      simp
    · simp [add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun z : v506607 N => z i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := hasFDerivAt_apply i y
    convert hp.mul hX using 1
    · ext z
      simp
    · ext v
      simp [Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]

theorem w519786 (G : MvPolynomial (Fin N) ℂ) {χ : v506607 n → v506607 N}
    {y : v506607 n} (hχ : DifferentiableAt ℂ χ y) (h0 : ∀ᶠ z in 𝓝 y, eval (χ z) G = 0)
    (v : v506607 n) :
    w466165 G (χ y) ⬝ᵥ fderiv ℂ χ y v = 0 := by
  have hG := (w538091 G (χ y)).comp y hχ.hasFDerivAt
  have w918091 : HasFDerivAt (fun z => eval (χ z) G) (0 : v506607 n →L[ℂ] ℂ) y :=
    (hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq h0
  have h1 := congrArg (fun L : v506607 n →L[ℂ] ℂ => L v) (hG.unique w918091)
  simpa [w466165, dotProduct] using h1

theorem w956447 {G : MvPolynomial (Fin N) ℂ} {e : ℕ} (hG : G.IsHomogeneous e)
    (y : v506607 N) :
    w466165 G y ⬝ᵥ y = e * eval y G := by
  have h := congrArg (eval y) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at h
  simp only [w466165, dotProduct]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem w294863 (Z : v748001 n) (S : Polynomial (MvPolynomial (Fin n) ℂ))
    {U : Set (v506607 n)} {τ : v506607 n → ℂ} (hU : Z.w166675 U τ) {y : v506607 n} (hy : y ∈ U) :
    DifferentiableAt ℂ (fun z => w021680 S (z, τ z) / eval z Z.w739387) y := by
  have hτ : DifferentiableAt ℂ τ y := hU.2.1.differentiableAt (hU.1.mem_nhds hy)
  have hd : eval y Z.w739387 ≠ 0 := (hU.2.2 y hy).2
  have w000881 : ∀ P : MvPolynomial (Fin n) ℂ, DifferentiableAt ℂ (fun z : v506607 n => eval z P) y :=
    fun P => (w538091 P y).differentiableAt
  have hnum : DifferentiableAt ℂ (fun z => w021680 S (z, τ z)) y := by
    simp only [w021680, Polynomial.eval₂_eq_sum_range]
    exact DifferentiableAt.fun_sum fun k _ => (w000881 _).mul (hτ.pow k)
  simp only [div_eq_mul_inv]
  exact hnum.fun_mul ((w000881 Z.w739387).fun_inv hd)

theorem w705481 {χ : v506607 n → v506607 N} {y : v506607 n}
    (h : ∀ i, DifferentiableAt ℂ (fun z => χ z i) y) (v : v506607 n) (i : Fin N) :
    fderiv ℂ χ y v i = fderiv ℂ (fun z => χ z i) y v := by
  change fderiv ℂ (fun z i => χ z i) y v i = _
  rw [fderiv_pi h]
  rfl

end w439130.w772194.w967689
