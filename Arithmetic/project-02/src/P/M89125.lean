import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M40294

noncomputable section

namespace w439130.w705092.w374723

open MvPolynomial Module w439130.V w439130.V.w618655
open MvPolynomial Module w439130.V w439130.V.w618655

namespace w444739

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem w770521 (d : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    w927390 d u = v511422 d u * ∏ k, (u k)⁻¹ := by
  unfold w927390 v511422
  rw [← Matrix.det_transpose (Matrix.of fun i j => d j (u i)), ← Matrix.det_diagonal,
    ← Matrix.det_mul]
  congr 1
  ext a k
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

theorem w713358 {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : w032380 O t)
    (p : MvPolynomial ι ℚ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_ratCast]; exact hO.1 a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO.2 j)

omit [CharZero K] in
theorem w654735 {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : ∀ j, t j ∈ O)
    (p : MvPolynomial ι ℤ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO j)

theorem v201910 (D : Fin n → Derivation ℚ K K) (t : Fin n → K) (h : w513250 D t)
    (i : Fin n) (p : MvPolynomial (Fin n) ℚ) : D i (aeval t p) = aeval t (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, pderiv_C, map_zero]; exact (D i).map_algebraMap a
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, h i j, Derivation.leibniz, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

theorem w136888 (q : MvPolynomial (Fin n) ℚ) (hq : Prime q) :
    ∃ i, pderiv i q ≠ 0 ∧ degreeOf i q ≠ 0 := by
  have w795580 : q.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    apply hq.not_isUnit
    have hc : q.coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at h0; exact hq.ne_zero h0
    rw [h0]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  obtain ⟨m, hm, i, hi⟩ : ∃ m ∈ q.support, ∃ x, m x ≠ 0 := by
    by_contra w713276
    push Not at w713276
    exact w795580 ((totalDegree_eq_zero_iff _ q).mpr w713276)
  refine ⟨i, ?_, ?_⟩
  · intro h0
    have h1 : (pderiv i q).coeff (m - Finsupp.single i 1) = 0 := by rw [h0]; simp
    rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact (mem_support_iff.mp hm) h
    · exact absurd h (by positivity)
  · rw [← mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_mem_support]
    exact ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩

omit [CharZero K] in
theorem w835024 (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K) (h : ∀ a b, M a b ∈ O) :
    M.det ∈ O := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem O _) (prod_mem fun k _ => h _ _)

theorem w807529 (w748681 : w780792) (O : ValuationSubring K) (z : Fin n → K)
    (D : Fin n → Derivation ℚ K K) (i : Fin n) (hz : IsTranscendenceBasis ℚ z)
    (hD : w513250 D z) (ha : v464271 O z i) (u : Fin n → K) : z i * w927390 D u ∈ O := by
  have hb := fun x => w748681 K O n z D i hz hD ha x
  unfold w927390
  set M := Matrix.of fun a k => D a (u k) / u k with hM
  have w557112 : z i * M.det = (M.updateRow i (z i • M i)).det := by
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  rw [w557112]
  apply w835024
  intro a k
  by_cases hai : a = i
  · subst hai
    have h1 := (hb (u k)).1.1
    rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc] at h1
    simpa [hM] using (O.valuation_le_one_iff _).mp h1
  · rw [Matrix.updateRow_ne hai]
    exact (O.valuation_le_one_iff _).mp ((hb (u k)).2 a hai).1

theorem v761929 (hF : w739132) (D : Fin n → Derivation ℚ K K) (z : Fin n → K)
    (hj : v511422 D z ≠ 0) : AlgebraicIndependent ℚ z ∧ ∃ D' : Fin n → Derivation ℚ K K,
      w513250 D' z ∧ ∀ u, w927390 D u = w927390 D' u * v511422 D z := by
  obtain ⟨h1, D', h2, h3⟩ := (hF K n D z).2 hj
  refine ⟨h1, D', h2, fun u => ?_⟩
  rw [w770521, w770521, h3]
  ring

theorem w407343 (τ z : Fin n → K) (hB : IsTranscendenceBasis ℚ τ) (hz : AlgebraicIndependent ℚ z) :
    IsTranscendenceBasis ℚ z :=
  hz.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge

theorem w460989 (O : ValuationSubring K) (τ : Fin n → K) (q : MvPolynomial (Fin n) ℚ)
    (i : Fin n) (w751579 : degreeOf i q ≠ 0) (hC : w032380 O τ)
    (hlt : O.valuation (aeval τ q) < 1)
    (hu : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval τ c) = 1) :
    v464271 O (Function.update τ i (aeval τ q)) i := by
  set z := Function.update τ i (aeval τ q) with w080598
  have w490566 : ∀ j, z j ∈ O := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [z] using w713358 O τ hC q
    · simpa [z, hj] using hC.2 j
  have hzi : z i = aeval τ q := by simp [z]
  intro h
  refine ⟨⟨hC.1, w490566⟩, by rw [hzi]; exact hlt, fun c _ hc => ?_⟩
  set b := c.modMonomial (Finsupp.single i 1) with w860044
  set a := c.divMonomial (Finsupp.single i 1) with w692773
  have hcab : c = X i * a + b := (divMonomial_add_modMonomial_single c i).symm
  have w055743 : b ≠ 0 := fun h0 => hc (X_dvd_iff_modMonomial_eq_zero.mpr h0)
  have w521748 : ∀ m ∈ b.support, m i = 0 := by
    intro m hm
    by_contra hmi
    apply mem_support_iff.mp hm
    exact coeff_modMonomial_of_le c (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmi))
  have hbz : aeval z b = aeval τ (map (algebraMap ℤ ℚ) b) := by
    rw [aeval_map_algebraMap, aeval_def, aeval_def]
    apply eval₂_congr
    intro j m hj hm
    have hji : j ≠ i := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hj) (w521748 m (mem_support_iff.mpr hm))
    simp [z, hji]
  have w392499 : ¬ q ∣ map (algebraMap ℤ ℚ) b := by
    rintro ⟨r, hr⟩
    have hbq : map (algebraMap ℤ ℚ) b ≠ 0 := by
      intro h0
      apply w055743
      exact map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm)
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hbq hr
    have w190203 : q ≠ 0 := by rintro rfl; rw [zero_mul] at hr; exact hbq hr
    have h1 := degreeOf_mul_eq (n := i) w190203 hr0
    rw [← hr] at h1
    have h2 : degreeOf i (map (algebraMap ℤ ℚ) b) = 0 := by
      rw [degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      exact (w521748 m (support_map_subset _ _ hm)).le
    omega
  have hvb : O.valuation (aeval z b) = 1 := by rw [hbz]; exact hu _ w392499
  have hva : O.valuation (aeval z (X i * a)) < 1 := by
    rw [map_mul, aeval_X, map_mul]
    have w350689 := (O.valuation_le_one_iff _).mpr (w654735 O z w490566 a)
    calc _ ≤ O.valuation (z i) * 1 := mul_le_mul' le_rfl w350689
      _ < 1 := by rw [mul_one, hzi]; exact hlt
  rw [hcab, map_add, Valuation.map_add_eq_of_lt_right _ (by rw [hvb]; exact hva)]
  exact hvb

end w444739

theorem w444739 : w210280 := by
  intro hAD w748681 hF d X O
  have hτ : AlgebraicIndependent ℚ X.τ := X.basis.1
  have w637352 : w513250 (⇑X.D) X.τ := X.dual
  constructor
  · intro q hq hC hlt hu
    obtain ⟨i, hpi, hdi⟩ := w444739.w136888 q hq
    set z := Function.update X.τ i (aeval X.τ q) with w080598
    have w083319 : v511422 (⇑X.D) z = aeval X.τ (pderiv i q) := by
      rw [(hF X.K X.n X.D X.τ).1 w637352 i _, w444739.v201910 _ _ w637352]
    have w751416 : v511422 (⇑X.D) z ≠ 0 := by
      rw [w083319]; intro h0; exact hpi (hτ (h0.trans (map_zero _).symm))
    obtain ⟨hzi, D', hD', hrel⟩ := w444739.v761929 hF _ z w751416
    have w802162 := w444739.w407343 X.τ z X.basis hzi
    have w925849 := w444739.w460989 O X.τ q i hdi hC hlt hu
    have w904699 : z i = aeval X.τ q := by simp [z]
    have w333658 : z i ≠ 0 := by
      rw [w904699]; intro h0; exact hq.ne_zero (hτ (h0.trans (map_zero _).symm))
    refine ⟨hAD X.K O X.n z i w333658 w925849, fun u => ?_⟩
    have hmem := w444739.w807529 w748681 O z D' i w802162 hD' w925849 u
    rw [hrel u, w083319, ← w904699, ← mul_assoc]
    exact mul_mem hmem (w444739.w713358 O X.τ hC _)
  · intro l hl
    set z := Function.update X.τ l (X.τ l)⁻¹ with w080598
    have w642605 : X.τ l ≠ 0 := hτ.ne_zero l
    have w147078 : z l = (X.τ l)⁻¹ := by simp [z]
    have w083319 : v511422 (⇑X.D) z = -(z l) ^ 2 := by
      rw [(hF X.K X.n X.D X.τ).1 w637352 l _, Derivation.leibniz_inv, w637352 l l, w147078]
      simp
    have w333658 : z l ≠ 0 := by rw [w147078]; exact inv_ne_zero w642605
    have w751416 : v511422 (⇑X.D) z ≠ 0 := by rw [w083319]; simp [w333658]
    obtain ⟨hzi, D', hD', hrel⟩ := w444739.v761929 hF _ z w751416
    have w802162 := w444739.w407343 X.τ z X.basis hzi
    refine ⟨hAD X.K O X.n z l w333658 hl, fun u => ?_⟩
    have hmem := w444739.w807529 w748681 O z D' l w802162 hD' hl u
    have w490566 : z l ∈ O := (hl 0).1.2 l
    rw [hrel u, w083319]
    have he : w927390 (fun a => D' a) u * -z l ^ 2 = (z l * w927390 D' u) * (-(z l)) := by
      ring
    rw [he]
    exact mul_mem hmem (O.neg_mem _ w490566)

end w439130.w705092.w374723
