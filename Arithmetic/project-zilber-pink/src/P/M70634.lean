import Mathlib
import P.M35830

set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix

theorem w380364 {j : ℕ} (T : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosSemidef) :
    ∃ F : Matrix (Fin j) (Fin j) ℝ, Fᵀ * F = T := by
  classical
  have hspec := hT.1.spectral_theorem
  set U : Matrix (Fin j) (Fin j) ℝ := (hT.1.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  set Dg : Matrix (Fin j) (Fin j) ℝ := diagonal (fun i => √(hT.1.eigenvalues i)) with w105040
  have hst : (star U)ᵀ = U := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  have w065424 : Dg * Dg = diagonal (RCLike.ofReal ∘ hT.1.eigenvalues) := by
    rw [w105040, diagonal_mul_diagonal]
    congr 1
    funext i
    simp [Real.mul_self_sqrt (hT.eigenvalues_nonneg i)]
  refine ⟨Dg * star U, ?_⟩
  conv_rhs => rw [hspec]
  rw [Unitary.conjStarAlgAut_apply, transpose_mul, hst, w105040, diagonal_transpose, ← w105040]
  rw [← w065424]
  simp only [Matrix.mul_assoc]
  rfl

theorem w227244 {j : ℕ} (W : Matrix (Fin j) (Fin j) ℝ) (hW : W.PosSemidef) :
    1 ≤ (1 + W).det ∧ ((1 + W).det ≤ 1 → W = 0) := by
  classical
  have hH : (1 + W).IsHermitian := (PosSemidef.one.add hW).isHermitian
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  set U : Matrix (Fin j) (Fin j) ℝ := (hH.eigenvectorUnitary : Matrix (Fin j) (Fin j) ℝ) with hU
  have w492985 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set L : Fin j → ℝ := hH.eigenvalues with hL
  have hD : star U * (1 + W) * U = diagonal (RCLike.ofReal ∘ L) := by
    rw [hspec]
    simp only [Matrix.mul_assoc]
    rw [w492985, Matrix.mul_one, ← Matrix.mul_assoc, w492985, Matrix.one_mul]
  have w102958 : star U * W * U = diagonal (RCLike.ofReal ∘ L) - 1 := by
    rw [← hD, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, w492985]
    abel
  have w790116 : (diagonal (RCLike.ofReal ∘ L) - 1 : Matrix (Fin j) (Fin j) ℝ).PosSemidef := by
    rw [← w102958]
    have h1 := hW.conjTranspose_mul_mul_same U
    rwa [conjTranspose_eq_transpose_of_trivial, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose] at h1
  have w255637 : ∀ i, 1 ≤ L i := fun i => by
    have h1 := w790116.diag_nonneg (i := i)
    simp [diagonal, one_apply] at h1
    linarith
  have w557112 : (1 + W).det = ∏ i, L i := by
    rw [hH.det_eq_prod_eigenvalues]
    simp [hL]
  constructor
  · rw [w557112]
    calc (1 : ℝ) = ∏ _i : Fin j, (1 : ℝ) := by simp
      _ ≤ ∏ i, L i := by
        first
        | exact Finset.prod_le_prod₀ (fun i _ => zero_le_one) (fun i _ => w255637 i)
        | (gcongr with i _; exact w255637 i)
  · intro hle
    rw [w557112] at hle
    have w264725 : ∀ i, L i = 1 := by
      intro i
      have h1 : L i * ∏ k ∈ Finset.univ.erase i, L k = ∏ k, L k := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
      have h2 : (1 : ℝ) ≤ ∏ k ∈ Finset.univ.erase i, L k := by
        calc (1 : ℝ) = ∏ _k ∈ Finset.univ.erase i, (1 : ℝ) := by simp
          _ ≤ ∏ k ∈ Finset.univ.erase i, L k := by
            first
            | exact Finset.prod_le_prod₀ (fun k _ => zero_le_one) (fun k _ => w255637 k)
            | (gcongr with k _; exact w255637 k)
      have h3 := w255637 i
      nlinarith
    have hdiag : diagonal (RCLike.ofReal ∘ L) = (1 : Matrix (Fin j) (Fin j) ℝ) := by
      rw [← diagonal_one]
      congr 1
      funext i
      simp [w264725 i]
    have h0 : star U * W * U = 0 := by rw [w102958, hdiag, sub_self]
    calc W = U * (star U * W * U) * star U := by
          simp only [Matrix.mul_assoc]
          rw [hUU', Matrix.mul_one, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

theorem w898995 {j : ℕ} (T Z : Matrix (Fin j) (Fin j) ℝ) (hT : T.PosDef) (w512847 : Z.PosSemidef) :
    T.det ≤ (T + Z).det ∧ ((T + Z).det ≤ T.det → Z = 0) := by
  classical
  obtain ⟨F, hF⟩ := w380364 T hT.posSemidef
  have w735590 : 0 < T.det := hT.det_pos
  have w930186 : F.det ≠ 0 := by
    intro h
    have h1 : T.det = 0 := by rw [← hF, det_mul, det_transpose, h, mul_zero]
    linarith
  have w594631 : IsUnit F.det := isUnit_iff_ne_zero.2 w930186
  have hW : ((F⁻¹)ᵀ * Z * F⁻¹).PosSemidef := by
    have h1 := w512847.conjTranspose_mul_mul_same F⁻¹
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hZ' : Z = Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [show Fᵀ * ((F⁻¹)ᵀ * Z * F⁻¹) * F = (Fᵀ * (F⁻¹)ᵀ) * Z * (F⁻¹ * F) by simp only [Matrix.mul_assoc]]
    rw [← transpose_mul, Matrix.nonsing_inv_mul _ w594631, transpose_one, Matrix.one_mul, Matrix.mul_one]
  have w658307 : T + Z = Fᵀ * (1 + (F⁻¹)ᵀ * Z * F⁻¹) * F := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hF, ← hZ']
  have w557112 : (T + Z).det = T.det * (1 + (F⁻¹)ᵀ * Z * F⁻¹).det := by
    rw [w658307, det_mul, det_mul, ← hF, det_mul, det_transpose]
    ring
  obtain ⟨h1, h2⟩ := w227244 _ hW
  constructor
  · rw [w557112]
    nlinarith
  · intro hle
    rw [w557112] at hle
    have h3 : (1 + (F⁻¹)ᵀ * Z * F⁻¹).det ≤ 1 := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      nlinarith
    rw [hZ', h2 h3, Matrix.mul_zero, Matrix.zero_mul]

theorem w617245 {n j : ℕ} (B : Matrix (Fin n) (Fin j) ℝ) (hB : B.rank = j) : Function.Injective B.mulVec := by
  have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have h2 : Module.finrank ℝ (LinearMap.range B.mulVecLin) = j := hB
  rw [h2, Module.finrank_fin_fun] at h1
  have h3 : Module.finrank ℝ (LinearMap.ker B.mulVecLin) = 0 := by omega
  have h4 : LinearMap.ker B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h3
  have h5 := LinearMap.ker_eq_bot.1 h4
  exact h5

theorem w959910 : w041642 := by
  classical
  intro n j Q S B hQ hP hB
  have w877092 := w617245 B hB
  have w717004 : Qᵀ = Q := by
    have h1 := hQ.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have w462405 : (Q * S)ᵀ = Q * S := by
    have h1 := hP.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have w659561 : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ.isUnit
  have w577635 : IsUnit (Q * S).det := (Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit
  have hPi : (Q * S)⁻¹.PosDef := hP.inv
  have w527213 : ((Q * S)⁻¹)ᵀ = (Q * S)⁻¹ := by rw [transpose_nonsing_inv, w462405]
  have hX : (Bᵀ * (Q * S) * B).PosDef := by
    have h1 := hP.conjTranspose_mul_mul_same w877092
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have hM : (Bᵀ * Q * B).PosDef := by
    have h1 := hQ.conjTranspose_mul_mul_same w877092
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  have w178899 : (Bᵀ * (Q * S) * B)ᵀ = Bᵀ * (Q * S) * B := by
    have h1 := hX.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have w245137 : (Bᵀ * Q * B)ᵀ = Bᵀ * Q * B := by
    have h1 := hM.1
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1
  have w815779 : IsUnit (Bᵀ * (Q * S) * B).det := (Matrix.isUnit_iff_isUnit_det _).1 hX.isUnit
  have w344452 : IsUnit (Bᵀ * Q * B).det := (Matrix.isUnit_iff_isUnit_det _).1 hM.isUnit
  have w598021 : (Bᵀ * (Q * S) * B)⁻¹.PosDef := hX.inv
  have w377216 : ((Bᵀ * (Q * S) * B)⁻¹)ᵀ = (Bᵀ * (Q * S) * B)⁻¹ := by rw [transpose_nonsing_inv, w178899]
  have w303935 : Function.Injective (Bᵀ * Q * B).mulVec := Matrix.mulVec_injective_iff_isUnit.2 hM.isUnit
  have w403273 : Q * S⁻¹ = Q * (Q * S)⁻¹ * Q := by
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ w659561, Matrix.mul_one]
  set P := Q * S with w799076
  set X := Bᵀ * P * B with w836095
  set M := Bᵀ * Q * B with w357003
  set D := Q * B - P * B * X⁻¹ * M with hD
  have w378312 : Dᵀ = Bᵀ * Q - M * (X⁻¹ * (Bᵀ * P)) := by
    rw [hD]
    simp only [transpose_sub, transpose_mul, w245137, w377216, w462405, w717004, transpose_transpose, Matrix.mul_assoc]
  have w014601 : ∀ K : Matrix (Fin j) (Fin j) ℝ, Bᵀ * (P * (B * K)) = X * K := by
    intro K; rw [w836095]; simp only [Matrix.mul_assoc]
  have w315479 : ∀ K : Matrix (Fin j) (Fin j) ℝ, Bᵀ * (Q * (B * K)) = M * K := by
    intro K; rw [w357003]; simp only [Matrix.mul_assoc]
  have w646646 : Bᵀ * (Q * B) = M := by rw [w357003, Matrix.mul_assoc]
  have hY : Bᵀ * (Q * S⁻¹) * B = M * X⁻¹ * M + Dᵀ * P⁻¹ * D := by
    rw [w403273, w378312, hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ w577635, Matrix.mul_nonsing_inv_cancel_left _ _ w577635]
    rw [w014601, w315479, w646646, Matrix.nonsing_inv_mul_cancel_left _ _ w815779]
    abel
  have w587675 : (M * X⁻¹ * M).PosDef := by
    have h1 := w598021.conjTranspose_mul_mul_same w303935
    rwa [conjTranspose_eq_transpose_of_trivial, w245137] at h1
  have w749334 : (Dᵀ * P⁻¹ * D).PosSemidef := by
    have h1 := hPi.posSemidef.conjTranspose_mul_mul_same D
    rwa [conjTranspose_eq_transpose_of_trivial] at h1
  obtain ⟨w110546, w469865⟩ := w898995 _ _ w587675 w749334
  have w477127 : X⁻¹.det * X.det = 1 := by rw [← det_mul, Matrix.nonsing_inv_mul _ w815779, det_one]
  have w909556 : (M * X⁻¹ * M).det * X.det = M.det ^ 2 := by
    rw [det_mul, det_mul]
    calc M.det * X⁻¹.det * M.det * X.det = M.det ^ 2 * (X⁻¹.det * X.det) := by ring
      _ = M.det ^ 2 := by rw [w477127, mul_one]
  have w437185 : 0 < X.det := hX.det_pos
  unfold w113447
  rw [hY]
  constructor
  · calc M.det ^ 2 = X.det * (M * X⁻¹ * M).det := by rw [← w909556]; ring
      _ ≤ X.det * (M * X⁻¹ * M + Dᵀ * P⁻¹ * D).det := mul_le_mul_of_nonneg_left w110546 w437185.le
  · intro hle
    have h1 : (M * X⁻¹ * M + Dᵀ * P⁻¹ * D).det ≤ (M * X⁻¹ * M).det := by
      have h2 : X.det * (M * X⁻¹ * M + Dᵀ * P⁻¹ * D).det ≤ X.det * (M * X⁻¹ * M).det := by
        rw [mul_comm X.det (M * X⁻¹ * M).det, w909556]
        exact hle
      exact le_of_mul_le_mul_left h2 w437185
    have w019127 := w469865 h1
    have w573381 : ∀ v, D *ᵥ v = 0 := by
      intro v
      by_contra w713276
      have hpos := hPi.dotProduct_mulVec_pos w713276
      have h3 : star (D *ᵥ v) ⬝ᵥ (P⁻¹ *ᵥ (D *ᵥ v)) = v ⬝ᵥ ((Dᵀ * P⁻¹ * D) *ᵥ v) := by
        rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v Dᵀ, vecMul_transpose]
      rw [h3, w019127, zero_mulVec, dotProduct_zero] at hpos
      exact lt_irrefl _ hpos
    have hD0 : D = 0 := by
      ext i k
      have h4 := congrFun (w573381 (Pi.single k 1)) i
      simpa [mulVec, dotProduct, Pi.single_apply] using h4
    have w794002 : Q * B = P * B * X⁻¹ * M := by
      rw [hD, sub_eq_zero] at hD0
      exact hD0
    have hB' : B = S * B * (X⁻¹ * M) := by
      have h5 : Q⁻¹ * (Q * B) = Q⁻¹ * (P * B * X⁻¹ * M) := by rw [w794002]
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ w659561, w799076] at h5
      calc B = Q⁻¹ * (Q * S * B * X⁻¹ * M) := h5
        _ = S * B * (X⁻¹ * M) := by
          simp only [Matrix.mul_assoc]
          rw [Matrix.nonsing_inv_mul_cancel_left _ _ w659561]
    have hKu : IsUnit (X⁻¹ * M).det := by
      rw [det_mul]
      exact (Matrix.isUnit_nonsing_inv_det _ w815779).mul w344452
    refine ⟨(X⁻¹ * M)⁻¹, ?_⟩
    calc S * B = S * B * ((X⁻¹ * M) * (X⁻¹ * M)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hKu, Matrix.mul_one]
      _ = (S * B * (X⁻¹ * M)) * (X⁻¹ * M)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B * (X⁻¹ * M)⁻¹ := by rw [← hB']

end w581521.w926680
