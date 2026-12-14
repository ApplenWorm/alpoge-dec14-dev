module
public import P.M48005

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

private lemma w144858 {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] (P : Matrix m k ℂ) (Q : Matrix k m ℂ) :
    (P * Q).det = ∑ p : m → k, (∏ i, Q (p i) i) * (P.submatrix id p).det := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id, Finset.prod_mul_distrib]
  ring

private lemma w409022 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hγ : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) :
    Cᵀ * A - Aᵀ * C = 0 ∧ Cᵀ * B - Aᵀ * D = -1 ∧ Dᵀ * A - Bᵀ * C = 1 ∧
      Dᵀ * B - Bᵀ * D = 0 := by
  have h := SymplecticGroup.mem_iff'.mp hγ
  rw [fromBlocks_transpose, Matrix.J, fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.mp h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    neg_mul] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]; exact h1
  · rw [sub_eq_add_neg]; exact h2
  · rw [sub_eq_add_neg]; exact h3
  · rw [sub_eq_add_neg]; exact h4

private lemma w853258 {X₁ X₂ Y₁ Y₂ E : Matrix (Fin g) (Fin g) ℤ}
    (h : X₁ᵀ * Y₁ - X₂ᵀ * Y₂ = E) :
    (X₁.map (Int.cast : ℤ → ℂ))ᵀ * Y₁.map (Int.cast : ℤ → ℂ) -
      (X₂.map (Int.cast : ℤ → ℂ))ᵀ * Y₂.map (Int.cast : ℤ → ℂ) = E.map (Int.cast : ℤ → ℂ) := by
  subst h
  ext i j
  simp [Matrix.mul_apply]

private lemma w148563 {A B C D : Matrix (Fin g) (Fin g) ℤ}
    (hγ : fromBlocks A B C D ∈ symplecticGroup (Fin g) ℤ) (σ τ : Matrix (Fin g) (Fin g) ℂ) :
    (σ * (C.map (Int.cast : ℤ → ℂ))ᵀ + (D.map (Int.cast : ℤ → ℂ))ᵀ) *
        (A.map (Int.cast : ℤ → ℂ) * τ + B.map (Int.cast : ℤ → ℂ)) -
      (σ * (A.map (Int.cast : ℤ → ℂ))ᵀ + (B.map (Int.cast : ℤ → ℂ))ᵀ) *
        (C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ)) = τ - σ := by
  obtain ⟨h1, h2, h3, h4⟩ := w409022 hγ
  have e1 := w853258 h1
  have e2 := w853258 h2
  have w694113 := w853258 h3
  have w033666 := w853258 h4
  have hneg : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 :=
    (map_neg (Int.castRingHom ℂ).mapMatrix 1).trans (by rw [map_one])
  simp only [Matrix.map_zero _ Int.cast_zero, hneg, Matrix.map_one _ Int.cast_zero
    Int.cast_one] at e1 e2 w694113 w033666
  set a := A.map (Int.cast : ℤ → ℂ)
  set b := B.map (Int.cast : ℤ → ℂ)
  set c := C.map (Int.cast : ℤ → ℂ)
  set d := D.map (Int.cast : ℤ → ℂ)
  have e : (σ * cᵀ + dᵀ) * (a * τ + b) - (σ * aᵀ + bᵀ) * (c * τ + d) =
      σ * (cᵀ * a - aᵀ * c) * τ + σ * (cᵀ * b - aᵀ * d) + (dᵀ * a - bᵀ * c) * τ +
        (dᵀ * b - bᵀ * d) := by noncomm_ring
  rw [e, e1, e2, w694113, w033666]
  noncomm_ring

private lemma w041609 (S : Matrix (Fin g) (Fin g) ℂ) :
    S - S.map (starRingEnd ℂ) = (2 * I) • (S.map Complex.im).map Complex.ofReal := by
  ext i j
  simp only [Matrix.sub_apply, map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sub_conj]
  push_cast
  ring

private lemma w489640 {S : Matrix (Fin g) (Fin g) ℂ} (hS : S.IsSymm) :
    Sᴴ = S.map (starRingEnd ℂ) := by
  ext i j
  rw [conjTranspose_apply, map_apply, hS.apply]
  rfl

private lemma w794657 {M N τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : IsUnit M.det) (hT : Mᵀ * N = Nᵀ * M) (hH : Mᴴ * N - Nᴴ * M = τ - τᴴ) :
    Mᴴ * ((N * M⁻¹).map Complex.im).map Complex.ofReal * M =
      (τ.map Complex.im).map Complex.ofReal := by
  have hNM : N * M⁻¹ * M = N := by rw [Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.mul_one]
  have hsymm : (N * M⁻¹).IsSymm := by
    have hN : Nᵀ = Mᵀ * N * M⁻¹ := by
      rw [hT, Matrix.mul_assoc, mul_nonsing_inv _ hM, Matrix.mul_one]
    rw [IsSymm, transpose_mul, hN, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
      mul_nonsing_inv _ hM, transpose_one, Matrix.one_mul]
  have key : Mᴴ * (N * M⁻¹ - (N * M⁻¹)ᴴ) * M = τ - τᴴ := by
    have e : Mᴴ * (N * M⁻¹ - (N * M⁻¹)ᴴ) * M = Mᴴ * (N * M⁻¹ * M) - (N * M⁻¹ * M)ᴴ * M := by
      rw [conjTranspose_mul (N * M⁻¹) M]
      noncomm_ring
    rw [e, hNM, hH]
  rw [w489640 hsymm, w489640 hτ, w041609, w041609,
    Matrix.mul_smul, Matrix.smul_mul] at key
  exact smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) key

private lemma w153072 (Y : Matrix (Fin g) (Fin g) ℝ) :
    (Y.map Complex.ofReal).det = (Y.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom Y).symm

private lemma w461300 {M : Matrix (Fin g) (Fin g) ℂ}
    {Y₁ Y₂ : Matrix (Fin g) (Fin g) ℝ}
    (h : Mᴴ * Y₁.map Complex.ofReal * M = Y₂.map Complex.ofReal) :
    normSq M.det * Y₁.det = Y₂.det := by
  have e := congrArg Matrix.det h
  rw [det_mul, det_mul, det_conjTranspose, w153072, w153072] at e
  have e' : ((normSq M.det * Y₁.det : ℝ) : ℂ) = Y₂.det := by
    rw [← e, ofReal_mul, normSq_eq_conj_mul_self, Complex.star_def]
    ring
  exact_mod_cast e'

private lemma w100965 (Y : Matrix (Fin g) (Fin g) ℝ) :
    (starRingEnd ℂ).mapMatrix (Y.map Complex.ofReal) = Y.map Complex.ofReal := by
  ext i j
  simp

private lemma w955156 {M : Matrix (Fin g) (Fin g) ℂ} {Y₁ Y₂ : Matrix (Fin g) (Fin g) ℝ}
    (hM : IsUnit M.det) (h : Mᴴ * Y₁.map Complex.ofReal * M = Y₂.map Complex.ofReal) :
    (M⁻¹ * M.map (starRingEnd ℂ))ᴴ * Y₂.map Complex.ofReal * (M⁻¹ * M.map (starRingEnd ℂ)) =
      Y₂.map Complex.ofReal := by
  have w640775 : (M.map (starRingEnd ℂ))ᴴ = Mᵀ := by
    ext i j
    simp [conjTranspose_apply]
  have hc : Mᵀ * Y₁.map Complex.ofReal * M.map (starRingEnd ℂ) = Y₂.map Complex.ofReal := by
    have e := congrArg (starRingEnd ℂ).mapMatrix h
    rw [map_mul, map_mul, w100965, w100965] at e
    have e1 : (starRingEnd ℂ).mapMatrix Mᴴ = Mᵀ := by
      ext i j
      simp [conjTranspose_apply]
    rw [e1] at e
    exact e
  calc (M⁻¹ * M.map (starRingEnd ℂ))ᴴ * Y₂.map Complex.ofReal * (M⁻¹ * M.map (starRingEnd ℂ))
      = (M⁻¹ * M.map (starRingEnd ℂ))ᴴ * (Mᴴ * Y₁.map Complex.ofReal * M) *
          (M⁻¹ * M.map (starRingEnd ℂ)) := by rw [h]
    _ = (M.map (starRingEnd ℂ))ᴴ * ((M * M⁻¹)ᴴ * Y₁.map Complex.ofReal * (M * M⁻¹)) *
          M.map (starRingEnd ℂ) := by
        rw [conjTranspose_mul M⁻¹, conjTranspose_mul M M⁻¹]
        simp only [Matrix.mul_assoc]
    _ = Y₂.map Complex.ofReal := by
        rw [mul_nonsing_inv _ hM, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, w640775, hc]

private def w537977 (τ Z : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ :=
  fromCols ((1 - Z) * (τ - τ.map (starRingEnd ℂ))⁻¹)
    (1 - (1 - Z) * (τ - τ.map (starRingEnd ℂ))⁻¹ * τ)

private lemma w126408 {C D : Matrix (Fin g) (Fin g) ℤ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hQ : IsUnit (τ - τ.map (starRingEnd ℂ)).det)
    (hM : IsUnit (C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ)).det) :
    fromCols (C.map (Int.cast : ℤ → ℂ)) (D.map (Int.cast : ℤ → ℂ)) =
      (C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ)) *
        w537977 τ ((C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ))⁻¹ *
          (C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ)).map (starRingEnd ℂ)) := by
  set c := C.map (Int.cast : ℤ → ℂ)
  set d := D.map (Int.cast : ℤ → ℂ)
  set M := c * τ + d with w357003
  have w688553 : ∀ X : Matrix (Fin g) (Fin g) ℤ,
      (starRingEnd ℂ).mapMatrix (X.map (Int.cast : ℤ → ℂ)) = X.map (Int.cast : ℤ → ℂ) := by
    intro X
    ext i j
    simp
  have w640775 : M.map (starRingEnd ℂ) = c * τ.map (starRingEnd ℂ) + d := by
    have e : M.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix M := rfl
    rw [e, w357003, map_add, map_mul, w688553, w688553]
    rfl
  have h1 : M * (1 - M⁻¹ * M.map (starRingEnd ℂ)) = c * (τ - τ.map (starRingEnd ℂ)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv _ hM,
      Matrix.one_mul, w640775, w357003]
    noncomm_ring
  rw [w537977, mul_fromCols]
  congr 1
  · rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, mul_nonsing_inv _ hQ, Matrix.mul_one]
  · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1,
      Matrix.mul_assoc c, mul_nonsing_inv _ hQ, Matrix.mul_one, w357003]
    abel

private lemma w421484 (A B C D : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    w072645 (fromBlocks A B C D) τ =
      C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ) := by
  simp [w072645]

private lemma w121977 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : IsUnit (w072645 γ τ).det) :
    (w072645 γ τ)ᴴ * ((w078386 γ τ).map Complex.im).map Complex.ofReal *
      w072645 γ τ = (τ.map Complex.im).map Complex.ofReal := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D : Matrix (Fin g) (Fin g) ℤ, γ = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks γ).symm⟩
  have w688553 : ∀ X : Matrix (Fin g) (Fin g) ℤ,
      (X.map (Int.cast : ℤ → ℂ))ᴴ = (X.map (Int.cast : ℤ → ℂ))ᵀ := by
    intro X
    ext i j
    simp [conjTranspose_apply]
  simp only [w078386, w067932, w072645, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂] at hM ⊢
  refine w794657 hτ hM ?_ ?_
  · rw [transpose_add, transpose_mul, transpose_add, transpose_mul, hτ.eq]
    exact sub_eq_zero.mp ((w148563 hγ τ τ).trans (sub_self τ))
  · simp only [conjTranspose_add, conjTranspose_mul, w688553]
    exact w148563 hγ τᴴ τ

open scoped MatrixOrder in
private lemma w104242 {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ S : Matrix (Fin g) (Fin g) ℝ, Sᴴ * S = Y := by
  have h0 : 0 ≤ Y := hY.posSemidef.nonneg
  refine ⟨CFC.sqrt Y, ?_⟩
  rw [(CFC.sqrt_nonneg Y).posSemidef.isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self Y h0

private lemma w017034 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (p : Fin g → Fin g ⊕ Fin g) :
    ∃ K : ℝ, ∀ Z : Matrix (Fin g) (Fin g) ℂ,
      Zᴴ * (τ.map Complex.im).map Complex.ofReal * Z = (τ.map Complex.im).map Complex.ofReal →
        ‖((w537977 τ Z).submatrix id p).det‖ ≤ K := by
  obtain ⟨S, hS⟩ := w104242 hτ.2
  have w776505 : (S.map Complex.ofReal)ᴴ * S.map Complex.ofReal =
      (τ.map Complex.im).map Complex.ofReal := by
    rw [← hS]
    ext i j
    simp [mul_apply, conjTranspose_apply]
  have w278744 : S.det ≠ 0 := by
    intro h0
    have h := hτ.2.det_pos
    rw [← hS, det_mul, h0, mul_zero] at h
    exact lt_irrefl _ h
  have hL : IsUnit (S.map Complex.ofReal).det := by
    rw [w153072]
    exact isUnit_iff_ne_zero.mpr (ofReal_ne_zero.mpr w278744)
  set L := S.map Complex.ofReal
  have hcont : Continuous fun V : Matrix (Fin g) (Fin g) ℂ =>
      ((w537977 τ (L⁻¹ * V * L)).submatrix id p).det := by
    have w512847 : Continuous fun V : Matrix (Fin g) (Fin g) ℂ => L⁻¹ * V * L :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have hF : Continuous fun V : Matrix (Fin g) (Fin g) ℂ => w537977 τ (L⁻¹ * V * L) := by
      refine continuous_pi fun i => continuous_pi fun k => ?_
      cases k with
      | inl j =>
        simp only [w537977, fromCols_apply_inl]
        exact ((continuous_const.sub w512847).matrix_mul continuous_const).matrix_elem i j
      | inr j =>
        simp only [w537977, fromCols_apply_inr]
        exact (continuous_const.sub (((continuous_const.sub w512847).matrix_mul
          continuous_const).matrix_mul continuous_const)).matrix_elem i j
    exact (hF.matrix_submatrix id p).matrix_det
  have w181343 : {V : Matrix (Fin g) (Fin g) ℂ | ∀ i j, ‖V i j‖ ≤ 1} =
      Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g => Metric.closedBall (0 : ℂ) 1 := by
    ext V
    constructor
    · intro h
      exact Set.mem_univ_pi.mpr fun i => Set.mem_univ_pi.mpr fun j => by simpa using h i j
    · intro h i j
      simpa using Set.mem_univ_pi.mp (Set.mem_univ_pi.mp h i) j
  have hK : IsCompact {V : Matrix (Fin g) (Fin g) ℂ | ∀ i j, ‖V i j‖ ≤ 1} := by
    rw [w181343]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  obtain ⟨K, w594884⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨K, fun Z w512847 => ?_⟩
  have hV : L * Z * L⁻¹ ∈ Matrix.unitaryGroup (Fin g) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    calc (L * Z * L⁻¹)ᴴ * (L * Z * L⁻¹) = (L⁻¹)ᴴ * (Zᴴ * (Lᴴ * L) * Z) * L⁻¹ := by
          rw [conjTranspose_mul, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = (L * L⁻¹)ᴴ * (L * L⁻¹) := by
          rw [w776505, w512847, ← w776505, conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hL, conjTranspose_one, Matrix.one_mul]
  have hmem : L * Z * L⁻¹ ∈ {V : Matrix (Fin g) (Fin g) ℂ | ∀ i j, ‖V i j‖ ≤ 1} :=
    fun i j => entry_norm_bound_of_unitary hV i j
  have w266882 : L⁻¹ * (L * Z * L⁻¹) * L = Z := by
    calc L⁻¹ * (L * Z * L⁻¹) * L = (L⁻¹ * L) * Z * (L⁻¹ * L) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [nonsing_inv_mul _ hL, Matrix.one_mul, Matrix.mul_one]
  simpa only [w266882] using w594884 _ hmem

private def w185016 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (p : Fin g → Fin g ⊕ Fin g) : ℤ :=
  ((fromCols γ.toBlocks₂₁ γ.toBlocks₂₂).submatrix id p).det

private lemma w873562 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (w072645 γ τ).det =
      ∑ p : Fin g → Fin g ⊕ Fin g, (∏ i, fromRows τ 1 (p i) i) * (w185016 γ p : ℂ) := by
  have h := w144858
    ((fromCols γ.toBlocks₂₁ γ.toBlocks₂₂).map (Int.cast : ℤ → ℂ)) (fromRows τ 1)
  rw [fromCols_map, fromCols_mul_fromRows, Matrix.mul_one] at h
  have hM : w072645 γ τ =
      γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := rfl
  rw [hM, h]
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  rw [w185016, ← fromCols_map]
  exact (RingHom.map_det (Int.castRingHom ℂ) _).symm

private lemma w517537 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (p : Fin g → Fin g ⊕ Fin g) :
    ∃ K : ℝ, ∀ γ ∈ symplecticGroup (Fin g) ℤ, IsUnit (w072645 γ τ).det →
      normSq (w072645 γ τ).det ≤ 1 → |(w185016 γ p : ℝ)| ≤ K := by
  obtain ⟨K, hK⟩ := w017034 hτ p
  refine ⟨K, fun γ hγ hM hle => ?_⟩
  have w512847 := w955156 hM (w121977 hγ hτ.1 hM)
  have hQ : IsUnit (τ - τ.map (starRingEnd ℂ)).det := by
    rw [w041609, det_smul, w153072]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _
      (mul_ne_zero two_ne_zero I_ne_zero)) (ofReal_ne_zero.mpr hτ.2.det_pos.ne'))
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D : Matrix (Fin g) (Fin g) ℤ, γ = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks γ).symm⟩
  rw [w421484] at hM hle w512847
  have hR := w126408 hQ hM
  have e1 : (w185016 (fromBlocks A B C D) p : ℂ) =
      ((fromCols (C.map (Int.cast : ℤ → ℂ)) (D.map (Int.cast : ℤ → ℂ))).submatrix id p).det := by
    rw [w185016, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, ← fromCols_map]
    exact RingHom.map_det (Int.castRingHom ℂ) _
  set M := C.map (Int.cast : ℤ → ℂ) * τ + D.map (Int.cast : ℤ → ℂ)
  have e : (w185016 (fromBlocks A B C D) p : ℂ) =
      M.det * ((w537977 τ (M⁻¹ * M.map (starRingEnd ℂ))).submatrix id p).det := by
    rw [e1, hR, ← det_mul]
    rfl
  have hM1 : ‖M.det‖ ≤ 1 := by
    have h2 : ‖M.det‖ ^ 2 ≤ 1 := by rw [← normSq_eq_norm_sq]; exact hle
    nlinarith [norm_nonneg M.det]
  rw [← Complex.norm_intCast, e, norm_mul]
  calc ‖M.det‖ * ‖((w537977 τ (M⁻¹ * M.map (starRingEnd ℂ))).submatrix id p).det‖
      ≤ 1 * K := mul_le_mul hM1 (hK _ w512847) (norm_nonneg _) zero_le_one
    _ = K := one_mul K

theorem w484844 : w293708 := by
  intro g τ hτ
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_mem _, fun _ _ => by simp⟩
  have w853981 := hτ.2.det_pos
  have w107972 : ∀ γ ∈ symplecticGroup (Fin g) ℤ, IsUnit (w072645 γ τ).det →
      ((w078386 γ τ).map Complex.im).det =
        (τ.map Complex.im).det / normSq (w072645 γ τ).det := by
    intro γ hγ hM
    have h := w461300 (w121977 hγ hτ.1 hM)
    have hpos : 0 < normSq (w072645 γ τ).det := normSq_pos.mpr hM.ne_zero
    rw [eq_div_iff hpos.ne', mul_comm]
    exact h
  have w523213 : ∀ γ, ¬ IsUnit (w072645 γ τ).det →
      ((w078386 γ τ).map Complex.im).det = 0 := by
    intro γ hM
    have h0 : w078386 γ τ = 0 := by
      rw [w078386, nonsing_inv_apply_not_isUnit _ hM, Matrix.mul_zero]
    have h1 : (0 : Matrix (Fin g) (Fin g) ℂ).map Complex.im = 0 := by
      ext
      simp
    rw [h0, h1]
    have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    exact det_zero
  choose K hK using w517537 hτ
  set T := {x : ℝ | ∃ γ ∈ symplecticGroup (Fin g) ℤ, IsUnit (w072645 γ τ).det ∧
    normSq (w072645 γ τ).det ≤ 1 ∧ normSq (w072645 γ τ).det = x}
  have w637173 : ∀ p, {n : ℤ | |(n : ℝ)| ≤ K p}.Finite := by
    intro p
    refine (Set.finite_Icc (-⌈K p⌉) ⌈K p⌉).subset fun n hn => ?_
    have h1 := Int.le_ceil (K p)
    have h2 : -(K p) ≤ (n : ℝ) ∧ (n : ℝ) ≤ K p := abs_le.mp hn
    constructor
    · have h3 : ((-⌈K p⌉ : ℤ) : ℝ) ≤ n := by
        push_cast
        linarith [h2.1]
      exact_mod_cast h3
    · have h3 : (n : ℝ) ≤ ⌈K p⌉ := by linarith [h2.2]
      exact_mod_cast h3
  have hfin : T.Finite := by
    refine ((Set.Finite.pi fun p => w637173 p).image fun w : (Fin g → Fin g ⊕ Fin g) → ℤ =>
      normSq (∑ p, (∏ i, fromRows τ 1 (p i) i) * (w p : ℂ))).subset ?_
    rintro x ⟨γ, hγ, hM, hle, rfl⟩
    refine ⟨w185016 γ, Set.mem_univ_pi.mpr fun p => hK p γ hγ hM hle, ?_⟩
    rw [w873562]
  have w313712 : w072645 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = 1 := by
    rw [← fromBlocks_one, w421484]
    simp
  have w713276 : T.Nonempty :=
    ⟨1, 1, one_mem _, by rw [w313712, det_one]; exact isUnit_one, by rw [w313712, det_one, map_one],
      by rw [w313712, det_one, map_one]⟩
  obtain ⟨x₀, hx₀, w159613⟩ := Set.exists_min_image T id hfin w713276
  obtain ⟨γ₀, w730233, w140021, w007298, rfl⟩ := hx₀
  refine ⟨γ₀, w730233, fun γ hγ => ?_⟩
  have w423248 : 0 < normSq (w072645 γ₀ τ).det := normSq_pos.mpr w140021.ne_zero
  rw [w107972 γ₀ w730233 w140021]
  by_cases hM : IsUnit (w072645 γ τ).det
  · rw [w107972 γ hγ hM]
    refine div_le_div_of_nonneg_left w853981.le w423248 ?_
    by_cases hle : normSq (w072645 γ τ).det ≤ 1
    · exact w159613 _ ⟨γ, hγ, hM, hle, rfl⟩
    · exact w007298.trans (not_le.mp hle).le
  · rw [w523213 γ hM]
    exact div_nonneg w853981.le w423248.le

end w439130.w611278
