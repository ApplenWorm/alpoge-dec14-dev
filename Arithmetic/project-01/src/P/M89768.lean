module

public import P.M35908

public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private def w074746 (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t => t.elim (f s z) fun j => fderiv ℂ (f s) z (Pi.single j 1)

private theorem w460596 (ℓ : (Fin g → ℂ) →L[ℂ] ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (j : Fin g) : ℓ (A *ᵥ Pi.single j 1) = ∑ k, ℓ (Pi.single k 1) * A k j := by
  have w573381 : A *ᵥ Pi.single j 1 = ∑ k, A k j • (Pi.single k 1 : Fin g → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [w573381, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private def w554272 (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  (fromBlocks A 0 0 (1 : Matrix PUnit.{1} PUnit.{1} ℂ)).submatrix
    (Equiv.optionEquivSumPUnit.{0} (Fin g)) (Equiv.optionEquivSumPUnit.{0} (Fin g))

private theorem w565950 (A : Matrix (Fin g) (Fin g) ℂ) : (w554272 A).det = A.det := by
  rw [w554272, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]

private theorem w123487 (f h : Option (Fin g) → (Fin g → ℂ) → ℂ)
    (e : (Fin g → ℂ) → ℂ) (ζ : Option (Fin g) → ℂ) (A : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (hA : IsUnit A.det) (hf : ∀ s, DifferentiableAt ℂ (f s) z)
    (hh : ∀ s, DifferentiableAt ℂ (h s) (A *ᵥ z)) (he : DifferentiableAt ℂ e z)
    (heq : ∀ s w, h s (A *ᵥ w) = ζ s * (e w * f s w)) (h0 : (w074746 f z).det = 0) :
    (w074746 h (A *ᵥ z)).det = 0 := by
  let L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hL : ∀ w, L w = A *ᵥ w := fun w => rfl
  have hderiv : ∀ s, (fderiv ℂ (h s) (A *ᵥ z)).comp L =
      ζ s • (e z • fderiv ℂ (f s) z + f s z • fderiv ℂ e z) := by
    intro s
    have h1 : HasFDerivAt (fun w => h s (L w)) ((fderiv ℂ (h s) (A *ᵥ z)).comp L) z :=
      (hh s).hasFDerivAt.comp z L.hasFDerivAt
    have h2 : HasFDerivAt (fun w => ζ s * (e w * f s w))
        (ζ s • (e z • fderiv ℂ (f s) z + f s z • fderiv ℂ e z)) z :=
      (he.hasFDerivAt.mul (hf s).hasFDerivAt).const_mul (ζ s)
    have w990265 : (fun w => h s (L w)) = fun w => ζ s * (e w * f s w) := by
      funext w
      rw [hL, heq]
    rw [w990265] at h1
    exact h1.unique h2
  let C : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun u t =>
    u.elim (t.elim (e z) fun j => fderiv ℂ e z (Pi.single j 1))
      fun k => t.elim 0 fun j => if k = j then e z else 0
  have w841431 : w074746 h (A *ᵥ z) * w554272 A =
      diagonal ζ * (w074746 f z * C) := by
    ext s t
    rw [diagonal_mul]
    cases t with
    | none =>
      simp [w074746, w554272, C, Matrix.mul_apply, Fintype.sum_option, heq, mul_comm]
    | some j =>
      have hj := congrArg (fun ℓ : (Fin g → ℂ) →L[ℂ] ℂ => ℓ (Pi.single j 1)) (hderiv s)
      simp only [ContinuousLinearMap.comp_apply, hL, w460596] at hj
      simp [w074746, w554272, C, Matrix.mul_apply, Fintype.sum_option, hj]
      ring
  have w557112 := congrArg Matrix.det w841431
  rw [det_mul, det_mul, det_mul, h0, zero_mul, mul_zero, w565950] at w557112
  exact (mul_eq_zero.mp w557112).resolve_right hA.ne_zero

private theorem w106828 (w898539 : w639254) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (c : w935068 g M) (z : Fin g → ℂ) :
    DifferentiableAt ℂ (fun w => w304546 M τ w c) z := by
  obtain ⟨ε, hε, -, hc⟩ := w898539 g M τ hτ
  have hmem : Metric.ball (0 : w574215 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) ∈
      nhds ((0 : w574215 g → ℂ), z) :=
    (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self hε, Set.mem_univ z⟩
  have hd := ((hc c).contDiffAt hmem).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℂ (fun w : Fin g → ℂ => ((0 : w574215 g → ℂ), w)) z :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have := hd.comp z hp
  simpa [Function.comp_def, w730529] using this

private theorem w662114 (s : ℂ) (N : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun w : Fin g → ℂ => s * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
  simp only [dotProduct, mulVec]
  fun_prop

theorem w787973 : w972625 := by
  intro hS hR hT w898539 w512847 g
  obtain ⟨c, hc, w418967⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := w512847 g c hc
  refine ⟨2 * max M₁ 1, by positivity, fun M hM hdvd τ hτ z => ?_⟩
  have hM2 : 2 ∣ M := dvd_trans (dvd_mul_right 2 _) hdvd
  have hle : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨γ, hγ, w932917⟩ := w418967 τ hτ
  have w278049 : w137641 (w078386 γ τ) := (hS g γ hγ τ hτ).2.1
  obtain ⟨π, ζ, -, -, w592256⟩ := hT g M hM2 γ hγ
  obtain ⟨s, A, N, -, hA, w365541⟩ := w592256 τ hτ
  obtain ⟨J, w513829⟩ := hM₁ M hle _ w278049 w932917 (A *ᵥ z)
  refine ⟨fun u => π.symm (J u), fun h0 => w513829 ?_⟩
  exact w123487 (fun u w => w304546 M τ w (π.symm (J u)))
    (fun u w => w304546 M (w078386 γ τ) w (J u))
    (fun w => s * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w))) (fun u => ζ (π.symm (J u))) A z hA
    (fun u => w106828 w898539 hτ _ z)
    (fun u => w106828 w898539 w278049 _ _)
    ((w662114 s N) z)
    (fun u w => by
      have hw := w365541 w (π.symm (J u))
      rw [Equiv.apply_symm_apply] at hw
      rw [hw]
      ring) h0

end w439130.w611278
