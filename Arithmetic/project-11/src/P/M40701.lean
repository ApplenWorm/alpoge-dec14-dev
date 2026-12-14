import P.M94612

section

noncomputable section
namespace w403962.w965034
open w439130 w439130.v447140
open MvPolynomial

def w946152 (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ i ∈ f.support, C (f.coeff i) * X 0 ^ i * X 1 ^ (d - i)

def w766725 : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
  finSuccEquiv ℚ 1

theorem w590847 {d : ℕ} {β C0 C1 C0' w853032 : ℝ} (h0 : C0 ≤ C0') (h1 : C1 ≤ w853032)
    (hF : w857120 d β C0 C1) : w857120 d β C0' w853032 := by
  intro F w203289 w392273 x y hxy w463900
  apply hF F w203289 w392273 x y hxy
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hxy (by simp [w206100])
  have hL := Real.log_nonneg (w981920 hF0)
  nlinarith [mul_le_mul_of_nonneg_right h1 hL]

theorem w624964 (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    w206100 (w946152 d f) x y = ∑ i ∈ f.support, f.coeff i * x ^ i * y ^ (d - i) := by
  simp [w206100, w946152, map_sum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem w422515 {K : Type*} [Field K] {d : ℕ} {f : Polynomial ℤ}
    (hd : f.natDegree ≤ d)
    (x y : ℤ) (hy : (y : K) ≠ 0) :
    ((w206100 (w946152 d f) x y : ℤ) : K) = (y : K) ^ d * (f.map (Int.castRingHom K)).eval
        ((x : K) / y) := by
  rw [w624964, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have w264240 : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have w590547 : (y : K) ^ d = (y : K) ^ i * (y : K) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' w264240]
  rw [w590547, div_pow]
  simp only [eq_intCast]
  field_simp

theorem w323738 (d : ℕ) (f : Polynomial ℤ) :
    w946152 d f =
      ∑ i ∈ f.support, monomial (Finsupp.single 0 i + Finsupp.single 1 (d - i)) (f.coeff i) := by
  unfold w946152
  apply Finset.sum_congr rfl
  intro i _
  first
  | rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
  | simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul]

theorem w124793 (d : ℕ) (f : Polynomial ℤ) (k : ℕ) :
    (w946152 d f).coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) = f.coeff k := by
  rw [w323738, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    rw [if_neg]
    intro h
    apply hik
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  · intro hk
    have : f.coeff k = 0 := by
      by_contra h
      exact hk (Polynomial.mem_support_iff.mpr h)
    simp [this]

theorem w909631 (d : ℕ) (f : Polynomial ℤ) : w859874 (w946152 d f) = v804937 f := by
  have hinj : ∀ i ∈ f.support, ∀ j ∈ f.support,
      (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) =
        Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (d - j) → i = j := by
    intro i _ j _ h
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  have hsub : (w946152 d f).support ⊆
      f.support.image (fun i => Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, w323738, coeff_sum] at hm
    obtain ⟨i, hi, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_monomial] at w713276
    split_ifs at w713276 with h
    · exact Finset.mem_image.mpr ⟨i, hi, h⟩
    · exact absurd rfl w713276
  unfold w859874 v804937
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [MvPolynomial.mem_support_iff, not_not] at hm
    simp [hm])]
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i _
  rw [w124793]

theorem w797842 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    (w946152 d f).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i hi
  have w264240 : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h := ((isHomogeneous_C (σ := Fin 2) (f.coeff i)).mul
      (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) i)).mul
    (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) (d - i))
  have e : 0 + i + (d - i) = d := by omega
  rwa [e] at h

theorem w440354 (d : ℕ) (f : Polynomial ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) (w946152 d f) =
      ∑ i ∈ f.support, C (f.coeff i : ℚ) * X 0 ^ i * X 1 ^ (d - i) := by
  simp [w946152, map_sum]

theorem w422030 (a : ℚ) (i j : ℕ) :
    w766725 (C a * X 0 ^ i * X 1 ^ j) = Polynomial.C (C a * X 0 ^ j) * Polynomial.X ^ i := by
  have h0 : w766725 (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have h1 : w766725 (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
    exact finSuccEquiv_X_succ
  have hc : w766725 (C a) = Polynomial.C (C a) := by
    first
    | exact finSuccEquiv_C ..
    | (have h := w766725.commutes a
       rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h
       exact h)
    | simp [w766725, finSuccEquiv_apply]
  rw [map_mul, map_mul, map_pow, map_pow, h0, h1, hc, Polynomial.C_mul, Polynomial.C_pow]
  ring

theorem w241449 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) (w946152 d f)) := by
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  obtain ⟨P, w799076⟩ : ∃ P, P = w766725
      (MvPolynomial.map (Int.castRingHom ℚ) (w946152 d f)) :=
    ⟨_, rfl⟩
  have hP : P = ∑ i ∈ f.support, Polynomial.C
      (C (f.coeff i : ℚ) * X 0 ^ (d - i)) * Polynomial.X ^ i := by
    rw [w799076, w440354, map_sum]
    simp only [w422030]
  have hPc : ∀ k, P.coeff k = C (f.coeff k : ℚ) * X 0 ^ (d - k) := by
    intro k
    rw [hP, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ∈ f.support
    · simp [hk]
    · have : f.coeff k = 0 := by
        by_contra h
        exact hk (Polynomial.mem_support_iff.mpr h)
      simp [hk, this]
  have hfd : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr w029106
    exact_mod_cast this
  have w513159 : P.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [hd]; exact_mod_cast hk)
      rw [hPc, this]
      simp
    · rw [hPc, Nat.sub_self, pow_zero, mul_one]
      simpa using hfd
  have w900255 : P.leadingCoeff = C (f.coeff d : ℚ) := by
    rw [Polynomial.leadingCoeff, w513159, hPc, Nat.sub_self, pow_zero, mul_one]
  have w577635 : IsUnit P.leadingCoeff := by
    rw [w900255]
    exact (isUnit_iff_ne_zero.mpr hfd).map C
  have w022361 : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)) = f.map (Int.castRingHom ℚ) := by
    ext k
    rw [Polynomial.coeff_map, hPc, Polynomial.coeff_map]
    simp
  intro a ha
  obtain ⟨b, hb⟩ := ha
  obtain ⟨A, w948971⟩ : ∃ A, A = w766725 a := ⟨_, rfl⟩
  have hA : P = A * A * w766725 b := by
    rw [w799076, hb, map_mul, map_mul, w948971]
  have w020695 : IsUnit A.leadingCoeff := by
    apply isUnit_of_dvd_unit _ w577635
    exact ⟨A.leadingCoeff * (w766725 b).leadingCoeff, by
      rw [hA, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul]
      ring⟩
  have hm : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))) *
      (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)))
      ∣ f.map (Int.castRingHom ℚ) :=
    ⟨(w766725 b).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)), by
      rw [← w022361, hA, Polynomial.map_mul, Polynomial.map_mul]⟩
  have hu := hirr.squarefree _ hm
  have w795580 : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).natDegree = A.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
        (w020695.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).ne_zero
  have h0 : A.natDegree = 0 := by
    rw [← w795580]
    exact Polynomial.natDegree_eq_zero_of_isUnit hu
  have w826601 : IsUnit A := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    apply Polynomial.isUnit_C.mpr
    have : A.leadingCoeff = A.coeff 0 := by rw [Polynomial.leadingCoeff, h0]
    rwa [← this]
  rw [w948971] at w826601
  simpa using w826601.map w766725.symm

theorem w069626 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (h2 : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (x y : ℤ) (hy : y ≠ 0) :
    w206100 (w946152 d f) x y ≠ 0 := by
  intro h0
  have w415551 : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have h := w422515 (K := ℚ) hd.le x y w415551
  rw [h0, Int.cast_zero] at h
  have w432456 : (f.map (Int.castRingHom ℚ)).IsRoot ((x : ℚ) / y) :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ w415551)
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr w432456
  have w795580 : (f.map (Int.castRingHom ℚ)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
    exact hd
  rw [Polynomial.degree_eq_natDegree hirr.ne_zero, w795580] at h1
  have : d = 1 := by exact_mod_cast h1
  omega

theorem w729142 (f : Polynomial ℤ) (z : ℝ) :
    (f.map (Int.castRingHom ℝ)).eval z = ∑ i ∈ f.support, (f.coeff i : ℝ) * z ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp

theorem w529157 {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) (w110546 : 1 ≤ d) (hf : f ≠ 0)
    (hL : 1 ≤ v804937 f) {α : ℝ} (hα : (f.map (Int.castRingHom ℝ)).eval α = 0) : |α| ≤ v804937 f := by
  by_cases h1 : |α| ≤ 1
  · linarith
  push_neg at h1
  have hdm : d ∈ f.support := by
    rw [← hd]
    exact Polynomial.natDegree_mem_support_of_nonzero hf
  rw [w729142, ← Finset.add_sum_erase _ _ hdm] at hα
  have hcd : f.coeff d ≠ 0 := by
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have hfd : 1 ≤ |(f.coeff d : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hcd
  have key : |α| ^ d ≤ (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * |α| ^ (d - 1) := by
    calc |α| ^ d ≤ |(f.coeff d : ℝ)| * |α| ^ d := le_mul_of_one_le_left
           (pow_nonneg (abs_nonneg _) _) hfd
      _ = |(f.coeff d : ℝ) * α ^ d| := by rw [abs_mul, abs_pow]
      _ = |∑ i ∈ f.support.erase d, (f.coeff i : ℝ) * α ^ i| := by
          rw [eq_neg_of_add_eq_zero_left hα, abs_neg]
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ) * α ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| * |α| ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hi1 : i ≠ d := Finset.ne_of_mem_erase hi
          have w264240 : i ≤ d := by
            have := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
            omega
          exact pow_le_pow_right₀ h1.le (by omega)
      _ = _ := by rw [Finset.sum_mul]
  have hsum : ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| ≤ v804937 f := by
    unfold v804937
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => abs_nonneg _)
  have hpos : 0 < |α| ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : |α| ^ d = |α| * |α| ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : |α| * |α| ^ (d - 1) ≤ v804937 f * |α| ^ (d - 1) := by
    rw [← hsplit]
    exact key.trans (mul_le_mul_of_nonneg_right hsum hpos.le)
  exact le_of_mul_le_mul_right h3 hpos

theorem v848100 {u v R : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ R) (w573381 : |v| ≤ R) :
    ∀ i : ℕ, |u ^ i - v ^ i| ≤ i * R ^ i * |u - v|
  | 0 => by simp
  | i + 1 => by
    have ih := v848100 hR hu w573381 i
    have e : u ^ (i + 1) - v ^ (i + 1) = u * (u ^ i - v ^ i) + v ^ i * (u - v) := by ring
    have w731994 : |v ^ i| ≤ R ^ i := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) w573381 i
    have w384496 : 0 ≤ R ^ i * |u - v| := mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _)
    have h3 : R ^ i * |u - v| ≤ R ^ i * |u - v| * R := le_mul_of_one_le_right w384496 hR
    rw [e]
    calc |u * (u ^ i - v ^ i) + v ^ i * (u - v)| ≤ |u| * |u ^ i - v ^ i| + |v ^ i| * |u - v| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ R * (i * R ^ i * |u - v|) + R ^ i * |u - v| :=
          add_le_add (mul_le_mul hu ih (abs_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_right w731994 (abs_nonneg _))
      _ ≤ ((i + 1 : ℕ) : ℝ) * R ^ (i + 1) * |u - v| := by
          push_cast
          rw [pow_succ]
          nlinarith [h3]

theorem w312723 {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) {u v R : ℝ} (hR : 1 ≤ R)
    (hu : |u| ≤ R) (w573381 : |v| ≤ R) :
    |(f.map (Int.castRingHom ℝ)).eval u - (f.map (Int.castRingHom ℝ)).eval v| ≤
      d * v804937 f * R ^ d * |u - v| := by
  rw [w729142, w729142, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ f.support, ((f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i)|
      ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (d * R ^ d * |u - v|) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_sub, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have w264240 : i ≤ d := by
          have := Polynomial.le_natDegree_of_mem_supp i hi
          omega
        calc |u ^ i - v ^ i| ≤ i * R ^ i * |u - v| := v848100 hR hu w573381 i
          _ ≤ d * R ^ d * |u - v| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul (by exact_mod_cast w264240) (pow_le_pow_right₀ hR w264240)
              (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    _ = d * v804937 f * R ^ d * |u - v| := by
        rw [← Finset.sum_mul]
        unfold v804937
        ring

theorem w885156 {d : ℕ} {β C0 C1 A B : ℝ} (hd : 3 ≤ d) (hβ : 0 < β)
    (w675720 : β ≤ d - Real.sqrt (2 * d)) (w819175 : 0 ≤ C0) (w821773 : 0 ≤ C1)
    (hA : 4 * (d : ℝ) ≤ A * β) (hB : 4 * ((d : ℝ) + 1) ≤ B * β) (hF : w857120 d β C0 C1) :
    w913962 d β (C0 + A + 4) (C1 + B) := by
  intro f hfd hirr α hα x y hy w463900
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have w372449 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hF0 : w206100 (w946152 d f) x y ≠ 0 := w069626 hfd
      (by omega) hirr x y hy.ne'
  have hLc : w859874 (w946152 d f) = v804937 f := w909631 d f
  have w831488 : 1 ≤ v804937 f := by
    rw [← hLc]
    apply w981920
    intro h
    apply hF0
    rw [h]
    simp [w206100]
  have w341834 : 0 ≤ Real.log (v804937 f) := Real.log_nonneg w831488
  have w671926 : 0 ≤ A := by nlinarith
  have hB0 : 0 ≤ B := by nlinarith
  have w289965 : 4 + A + B * Real.log (v804937 f) ≤ Real.log y := by
    nlinarith [mul_nonneg w821773 w341834]
  have hy1 : (1 : ℝ) < y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos hY.le hc
    nlinarith [mul_nonneg hB0 w341834]
  by_cases h1 : 1 ≤ |α - x / y|
  · have hs : 0 < Real.sqrt (2 * d) + 2 * β := by positivity
    calc (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg hy1 (by linarith)
      _ ≤ |α - x / y| := h1
  push_neg at h1
  have w592869 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have w150875 : |α| ≤ v804937 f := w529157 hfd (by omega) w029106 w831488 w592869
  have hrR : |(x : ℝ) / y| ≤ v804937 f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := w312723 hfd (by linarith : (1 : ℝ) ≤ v804937 f + 1) hrR
      (by linarith : |α| ≤ v804937 f + 1)
  rw [w592869, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have w573381 := w422515 (K := ℝ) hfd.le x y hY.ne'
  have w213830 : |((w206100 (w946152 d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * v804937 f * (v804937 f + 1) ^ d * |α - x / y|) := by
    rw [w573381, abs_mul, abs_pow, abs_of_pos hY]
    exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)
  have hM : (y : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := by
    rw [abs_of_pos hY]
    exact le_max_right _ _
  have w500537 : C0 + C1 * Real.log (w859874 (w946152 d f)) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
    rw [hLc]
    have := Real.log_le_log hY hM
    nlinarith [mul_nonneg hB0 w341834]
  have w800715 := hF (w946152 d f) (w797842 hfd.le)
    (w241449 hfd hirr) x y hF0 w500537
  have w356727 : (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) ≤
      (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) :=
    Real.rpow_le_rpow hY.le hM (by linarith)
  have w445726 : 0 < v804937 f := by linarith
  have w157310 : 0 < v804937 f + 1 := by linarith
  have w541066 : 0 < (d : ℝ) * v804937 f * (v804937 f + 1) ^ d := mul_pos (mul_pos w372449 w445726)
      (pow_pos w157310 d)
  have w714531 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos w372449
  have w203211 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have w594416 : Real.log (v804937 f + 1) ≤ 1 + Real.log (v804937 f) := by
    have h2 : v804937 f + 1 ≤ 2 * v804937 f := by linarith
    have := Real.log_le_log w157310 h2
    rw [Real.log_mul two_ne_zero w445726.ne'] at this
    linarith
  have w913212 : Real.log ((d : ℝ) * v804937 f * (v804937 f + 1) ^ d) ≤ 2 * d - 1 + (d + 1) * Real.log
      (v804937 f) := by
    rw [Real.log_mul (mul_pos w372449 w445726).ne' (pow_ne_zero _ w157310.ne'),
      Real.log_mul w372449.ne' w445726.ne', Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left w594416 w372449.le]
  have w655561 : 2 * d - 1 + (d + 1) * Real.log (v804937 f) ≤ β * Real.log y := by
    nlinarith [mul_le_mul_of_nonneg_left w289965 hβ.le, mul_nonneg (sub_nonneg.mpr hB) w341834,
      mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1) w341834]
  have key : (d : ℝ) * v804937 f * (v804937 f + 1) ^ d ≤ (y : ℝ) ^ β := by
    rw [← Real.log_le_log_iff w541066 (Real.rpow_pos_of_pos hY β), Real.log_rpow hY]
    linarith
  have w354342 : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) =
      (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hY, ← Real.rpow_add hY]
    congr 1
    ring
  have hpos : 0 < (y : ℝ) ^ d * (y : ℝ) ^ β := mul_pos (pow_pos hY d) (Real.rpow_pos_of_pos hY β)
  have hfin : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) <
      |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by
    rw [w354342]
    calc (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β)
        ≤ (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := w356727
      _ < |((w206100 (w946152 d f) x y : ℤ) : ℝ)| := w800715
      _ ≤ (y : ℝ) ^ d * (d * v804937 f * (v804937 f + 1) ^ d * |α - x / y|) := w213830
      _ ≤ (y : ℝ) ^ d * ((y : ℝ) ^ β * |α - x / y|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key (abs_nonneg _))
              (pow_nonneg hY.le _)
      _ = |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by ring
  exact lt_of_mul_lt_mul_right hfin hpos.le

theorem w093158 : w451998 := by
  intro hR d hd β hβ w675720
  obtain ⟨C0, C1, hF⟩ := hR d hd β hβ w675720
  have w814361 : β ≠ 0 := hβ.ne'
  refine ⟨max C0 0 + 4 * d / β + 4, max C1 0 + 4 * (d + 1) / β, ?_⟩
  exact w885156 hd hβ w675720 (le_max_right _ _) (le_max_right _ _)
    (le_of_eq (by field_simp)) (le_of_eq (by field_simp))
    (w590847 (le_max_left _ _) (le_max_left _ _) hF)

end w403962.w965034
