module
public import P.M48005

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex ComplexConjugate

variable {g : ℕ}

private lemma w479013 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₁ = 0 ∧
    γ.toBlocks₂₁ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₁ᵀ * γ.toBlocks₂₂ = -1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₁ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₁ = 1 ∧
    γ.toBlocks₂₂ᵀ * γ.toBlocks₁₂ - γ.toBlocks₁₂ᵀ * γ.toBlocks₂₂ = 0 := by
  have h := SymplecticGroup.mem_iff'.mp hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.mp h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]; simpa using h1
  · rw [sub_eq_add_neg]; simpa using h2
  · rw [sub_eq_add_neg]; simpa using h3
  · rw [sub_eq_add_neg]; simpa using h4

private abbrev w986648 (P : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  P.map (Int.cast : ℤ → ℂ)

private lemma w232674 (P Q : Matrix (Fin g) (Fin g) ℤ) :
    w986648 (P * Q) = w986648 P * w986648 Q := by
  ext i j; simp [Matrix.mul_apply]

private lemma w605590 {P Q R S Z : Matrix (Fin g) (Fin g) ℤ}
    (h : Pᵀ * Q - Rᵀ * S = Z) : (w986648 P)ᵀ * w986648 Q - (w986648 R)ᵀ * w986648 S = w986648 Z := by
  subst h; ext i j; simp [Matrix.mul_apply]

private lemma w251946 (P : Matrix (Fin g) (Fin g) ℤ) :
    (w986648 P)ᴴ = (w986648 P)ᵀ := by
  ext i j; simp [conjTranspose_apply]

private lemma w079158 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    X - Xᴴ = (2 * I) • (X.map Complex.im).map (Complex.ofReal) := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, hX.apply, Matrix.smul_apply, map_apply,
    smul_eq_mul]
  rw [Complex.star_def, Complex.sub_conj]
  push_cast; ring

private lemma w648882 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : IsUnit (w072645 γ τ).det) (hW : (w078386 γ τ).IsSymm) :
    ((w078386 γ τ).map Complex.im).det *
      Complex.normSq (w072645 γ τ).det = (τ.map Complex.im).det := by
  obtain ⟨r1, r2, w080042, w773159⟩ := w479013 hγ
  have c1 := w605590 r1
  have c2 := w605590 r2
  have w915672 := w605590 w080042
  have w905775 := w605590 w773159
  set M := w072645 γ τ with w357003
  set N := w067932 γ τ with w902749
  set W := w078386 γ τ with w591657
  have w550440 : W * M = N := by
    rw [w591657, w078386, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM, Matrix.mul_one]
  have hMN : Mᴴ * N - Nᴴ * M = τ - τᴴ := by
    have e1 : Mᴴ = τᴴ * (w986648 γ.toBlocks₂₁)ᵀ + (w986648 γ.toBlocks₂₂)ᵀ := by
      rw [w357003, w072645, conjTranspose_add, conjTranspose_mul,
        w251946, w251946]
    have e2 : Nᴴ = τᴴ * (w986648 γ.toBlocks₁₁)ᵀ + (w986648 γ.toBlocks₁₂)ᵀ := by
      rw [w902749, w067932, conjTranspose_add, conjTranspose_mul,
        w251946, w251946]
    have w694113 : Mᴴ * N - Nᴴ * M =
        τᴴ * ((w986648 γ.toBlocks₂₁)ᵀ * w986648 γ.toBlocks₁₁ -
          (w986648 γ.toBlocks₁₁)ᵀ * w986648 γ.toBlocks₂₁) * τ +
        τᴴ * ((w986648 γ.toBlocks₂₁)ᵀ * w986648 γ.toBlocks₁₂ -
          (w986648 γ.toBlocks₁₁)ᵀ * w986648 γ.toBlocks₂₂) +
        ((w986648 γ.toBlocks₂₂)ᵀ * w986648 γ.toBlocks₁₁ -
          (w986648 γ.toBlocks₁₂)ᵀ * w986648 γ.toBlocks₂₁) * τ +
        ((w986648 γ.toBlocks₂₂)ᵀ * w986648 γ.toBlocks₁₂ -
          (w986648 γ.toBlocks₁₂)ᵀ * w986648 γ.toBlocks₂₂) := by
      rw [e1, e2, w357003, w902749, w072645, w067932]
      noncomm_ring
    rw [w694113, c1, c2, w915672, w905775]
    have z : w986648 (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
    have o : w986648 (1 : Matrix (Fin g) (Fin g) ℤ) = 1 := by ext i j; simp [one_apply]
    have n : w986648 (-1 : Matrix (Fin g) (Fin g) ℤ) = -1 := by ext i j; simp [one_apply]
    rw [z, o, n]
    noncomm_ring
  have key : Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M =
      (τ.map Complex.im).map Complex.ofReal := by
    have w310647 : (2 * I : ℂ) ≠ 0 := by simp
    have : (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M) =
        (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := by
      calc (2 * I) • (Mᴴ * ((W.map Complex.im).map Complex.ofReal) * M)
          = Mᴴ * ((2 * I) • (W.map Complex.im).map Complex.ofReal) * M := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = Mᴴ * (W - Wᴴ) * M := by rw [w079158 hW]
        _ = Mᴴ * N - Nᴴ * M := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Mᴴ W, w550440,
              ← conjTranspose_mul, w550440]
        _ = τ - τᴴ := hMN
        _ = (2 * I) • ((τ.map Complex.im).map Complex.ofReal) := w079158 hτ
    exact smul_right_injective _ w310647 this
  have w557112 := congrArg Matrix.det key
  rw [det_mul, det_mul, det_conjTranspose] at w557112
  have w047157 : ((W.map Complex.im).map Complex.ofReal).det = ((W.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  have w095221 : ((τ.map Complex.im).map Complex.ofReal).det = ((τ.map Complex.im).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom _).symm
  rw [w047157, w095221] at w557112
  apply Complex.ofReal_injective
  push_cast
  rw [← w557112, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

private def w743430 (U V S : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ (S * V) 0 V

private lemma w382129 {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (hS : Sᵀ = S) : w743430 U V S ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, w743430, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  have h1 : (V * U)ᵀ = 1 := by rw [hVU, transpose_one]
  rw [transpose_mul] at h1
  congr 1
  · simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
      Matrix.neg_mul, transpose_mul, hS]
    rw [transpose_transpose, Matrix.mul_assoc, hVU, Matrix.mul_one, ← Matrix.mul_assoc, h1,
      Matrix.one_mul]
    simp
  · simp [h1]
  · simp [hVU]
  · simp

private lemma w456342 {U V S : Matrix (Fin g) (Fin g) ℤ} (hVU : V * U = 1)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    w078386 (w743430 U V S) τ = w986648 Uᵀ * τ * w986648 U + w986648 S := by
  have hUV : U * V = 1 := mul_eq_one_comm.mp hVU
  have hinv : (w986648 V)⁻¹ = w986648 U := by
    apply Matrix.inv_eq_left_inv
    rw [← w232674, hUV]; ext i j; simp [one_apply]
  have hVU' : w986648 V * w986648 U = 1 := by
    rw [← w232674, hVU]; ext i j; simp [one_apply]
  have h0 : w986648 (0 : Matrix (Fin g) (Fin g) ℤ) = 0 := by ext; simp
  simp only [w078386, w067932, w072645, w743430,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  change (w986648 Uᵀ * τ + w986648 (S * V)) * (w986648 0 * τ + w986648 V)⁻¹ = _
  rw [h0, Matrix.zero_mul, zero_add, hinv, Matrix.add_mul, w232674, Matrix.mul_assoc (w986648 S),
    hVU', Matrix.mul_one]

private def w635359 (k : Fin g) (a b : ℤ) : Matrix (Fin g) (Fin g) ℤ :=
  diagonal fun i => if i = k then a else b

private def w227384 (k : Fin g) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks (w635359 k 0 1) (w635359 k (-1) 0) (w635359 k 1 0) (w635359 k 0 1)

private lemma w251358 (k : Fin g) :
    w227384 k ∈ symplecticGroup (Fin g) ℤ := by
  rw [SymplecticGroup.mem_iff, w227384, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [w635359, diagonal_transpose, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
    zero_add, add_zero, Matrix.neg_mul, diagonal_mul_diagonal]
  congr 1 <;> ext i j <;> simp [diagonal_apply, one_apply] <;> split_ifs <;> simp_all

private lemma w342623 (k : Fin g) (hk : k.val = 0)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (w072645 (w227384 k) τ).det = τ k k := by
  have entry : ∀ i j, w072645 (w227384 k) τ i j =
      (if i = k then τ i j else 0) + (if i = j ∧ i ≠ k then 1 else 0) := by
    intro i j
    simp only [w072645, w227384, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, w635359]
    by_cases hik : i = k <;> by_cases hij : i = j <;>
      simp [diagonal_apply, Matrix.add_apply, Matrix.diagonal_mul, hik, hij]
  rw [det_of_isUpperTriangular]
  · rw [Finset.prod_eq_single k]
    · simp [entry]
    · intro i _ hik; simp [entry, hik]
    · simp
  · intro i j hji
    rw [entry]
    have hik : i ≠ k := by
      rintro rfl
      simp only [id] at hji
      rw [Fin.lt_def, hk] at hji
      omega
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hji
    simp [hik, hij]

private lemma w071113 (P : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    (w986648 Pᵀ * τ * w986648 P).map Complex.im =
      (P.map (Int.cast : ℤ → ℝ))ᵀ * τ.map Complex.im * P.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Finset.sum_mul]

private lemma w883032 (w301784 : w826121) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ)
    (hmax : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((w078386 γ τ).map Complex.im).det ≤ (τ.map Complex.im).det)
    (k : Fin g) (hk : k.val = 0) (w795422 : |(τ k k).re| ≤ 1 / 2) : 1 / 2 ≤ (τ k k).im := by
  have hσ := w251358 k
  obtain ⟨hunit, w297726, -⟩ := w301784 g _ hσ τ hτ
  have w759487 := w648882 hσ hτ.1 hunit w297726.1
  rw [w342623 k hk] at w759487
  have h1 := hmax _ hσ
  have hp1 : 0 < ((w078386 (w227384 k) τ).map Complex.im).det :=
    w297726.2.det_pos
  have hns : 1 ≤ Complex.normSq (τ k k) := by
    by_contra h
    push Not at h
    nlinarith [mul_lt_mul_of_pos_left h hp1]
  have hpos : 0 < (τ k k).im := hτ.2.diag_pos (i := k)
  rw [Complex.normSq_apply] at hns
  have w584730 : (τ k k).re * (τ k k).re ≤ 1 / 4 := by
    have := abs_le.mp w795422
    nlinarith
  nlinarith

theorem w462823 : w453798 := by
  intro w301784 w475662 hMax g
  obtain ⟨w335936, hcM, hM⟩ := w475662 g
  refine ⟨min w335936 (1 / 2), lt_min hcM (by norm_num), fun τ hτ => ?_⟩
  obtain ⟨γ₀, w730233, hmax⟩ := hMax g τ hτ
  have w040583 : w137641 (w078386 γ₀ τ) := (w301784 g γ₀ w730233 τ hτ).2.1
  obtain ⟨U, hU, w073605⟩ := hM ((w078386 γ₀ τ).map Complex.im) w040583.2
  simp only at w073605
  obtain ⟨w059894, hoff, w540136⟩ := w073605
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  set τ₁ := w078386 γ₀ τ with hτ₁
  set τ' := w986648 Uᵀ * τ₁ * w986648 U with hτ'
  have w720290 : τ'ᵀ = τ' := by
    have e1 : (w986648 U)ᵀ = w986648 Uᵀ := by ext; simp
    have e2 : (w986648 Uᵀ)ᵀ = w986648 U := by ext; simp
    rw [hτ', transpose_mul, transpose_mul, w040583.1.eq, e1, e2, Matrix.mul_assoc]
  set S : Matrix (Fin g) (Fin g) ℤ := fun i j => -round ((τ' i j).re) with w677583
  have hS : Sᵀ = S := by
    ext i j
    have := congrFun (congrFun w720290 i) j
    simp only [transpose_apply] at this
    show -round (τ' j i).re = -round (τ' i j).re
    rw [this]
  have w437305 := w382129 hVU hS
  have hγ := mul_mem w437305 w730233
  refine ⟨_, hγ, ?_⟩
  have hcomp : w078386 (w743430 U U⁻¹ S * γ₀) τ = τ' + w986648 S := by
    rw [(w301784 g γ₀ w730233 τ hτ).2.2 _ w437305, w456342 hVU]
  set τ₂ := w078386 (w743430 U U⁻¹ S * γ₀) τ with hτ₂
  have w132845 : w137641 τ₂ := (w301784 g _ hγ τ hτ).2.1
  have hY : τ₂.map Complex.im =
      (U.map (Int.cast : ℤ → ℝ))ᵀ * τ₁.map Complex.im * U.map (Int.cast : ℤ → ℝ) := by
    rw [hcomp, ← w071113 U τ₁]
    ext i j
    simp [hτ']
  have w557112 : (τ₂.map Complex.im).det = (τ₁.map Complex.im).det := by
    have hdU : (U.map (Int.cast : ℤ → ℝ)).det = (U.det : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) U).symm
    rw [hY, det_mul, det_mul, det_transpose, hdU]
    rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]
  have w995832 : ∀ γ ∈ symplecticGroup (Fin g) ℤ,
      ((w078386 γ τ₂).map Complex.im).det ≤ (τ₂.map Complex.im).det := by
    intro γ' hγ'
    rw [← (w301784 g _ hγ τ hτ).2.2 γ' hγ', w557112]
    exact hmax _ (mul_mem hγ' hγ)
  have w795422 : ∀ i j, |(τ₂ i j).re| ≤ 1 / 2 := by
    intro i j
    rw [hcomp]
    have := abs_sub_round (τ' i j).re
    have e : w986648 S i j = ((-round (τ' i j).re : ℤ) : ℂ) := rfl
    rw [Matrix.add_apply, e, Complex.add_re, Complex.intCast_re]
    push_cast
    simpa [sub_eq_add_neg] using this
  rw [← hY] at w059894 hoff w540136
  simp only [Matrix.map_apply] at w059894 hoff
  have w623877 : ∀ i : Fin g, 1 / 2 ≤ (τ₂ i i).im := by
    intro i
    have hk : (⟨0, i.pos⟩ : Fin g).val = 0 := rfl
    have := w883032 w301784 w132845 w995832 ⟨0, i.pos⟩ hk (w795422 _ _)
    exact this.trans (w059894 _ _ (by rw [Fin.le_def]; exact Nat.zero_le _))
  have hsym : ∀ i j, (τ₂ j i).im = (τ₂ i j).im := fun i j => by rw [w132845.1.apply]
  have hc1 : min w335936 (1 / 2) ≤ 1 := (min_le_right _ _).trans (by norm_num)
  refine ⟨fun i => (min_le_right _ _).trans (w623877 i), fun i j => ?_, fun m => ?_, w795422⟩
  · have key : |(τ₂ i j).im| ≤ min (τ₂ i i).im (τ₂ j j).im := by
      rcases lt_trichotomy i j with h | h | h
      · have h1 := hoff i j h
        have h2 := w059894 i j h.le
        have h3 := w623877 i
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
      · subst h
        rw [abs_of_pos (by linarith [w623877 i]), min_self]
      · have h1 := hoff j i h
        have h2 := w059894 j i h.le
        have h3 := w623877 j
        rw [hsym] at h1
        exact le_min (by linarith [abs_nonneg (τ₂ i j).im]) (by linarith [abs_nonneg (τ₂ i j).im])
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans key
  · have hs : 0 ≤ ∑ i, (τ₂ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [w623877 i]) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans (w540136 m)

end w439130.w611278
