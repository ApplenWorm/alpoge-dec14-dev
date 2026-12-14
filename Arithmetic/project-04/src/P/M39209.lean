import Mathlib
import P.M28223
import P.M68368

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.G.w996529

open Height MvPolynomial AdmissibleAbsValues

noncomputable section

variable {K : Type*} [Field K]

def v454453 (a b : ℕ) (c : K) : MvPolynomial (Fin 2) K :=
  monomial (Finsupp.single 0 a + Finsupp.single 1 b) c

theorem w970798 (a b : ℕ) (c : K) : (v454453 a b c).IsHomogeneous (a + b) :=
  isHomogeneous_monomial c (by simp)

theorem w301295 (a b : ℕ) (c : K) (x : Fin 2 → K) :
    eval x (v454453 a b c) = c * x 0 ^ a * x 1 ^ b := by
  rw [v454453, eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [mul_assoc]

theorem w362796 (v : AbsoluteValue K ℝ) (p : MvPolynomial (Fin 2) K) :
    (AddMonoidAlgebra.coeff p).sum (fun _ c => v c) = ∑ s ∈ p.support, v (p.coeff s) := rfl

theorem w744078 (v : AbsoluteValue K ℝ) (p q : MvPolynomial (Fin 2) K) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤
      ∑ s ∈ p.support, v (p.coeff s) + ∑ s ∈ q.support, v (q.coeff s) := by
  classical
  have h1 : ∑ s ∈ (p + q).support, v ((p + q).coeff s) =
      ∑ s ∈ p.support ∪ q.support, v ((p + q).coeff s) :=
    Finset.sum_subset support_add (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  have h2 : ∑ s ∈ p.support, v (p.coeff s) = ∑ s ∈ p.support ∪ q.support, v (p.coeff s) :=
    Finset.sum_subset Finset.subset_union_left
      (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  have h3 : ∑ s ∈ q.support, v (q.coeff s) = ∑ s ∈ p.support ∪ q.support, v (q.coeff s) :=
    Finset.sum_subset Finset.subset_union_right
      (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => by rw [MvPolynomial.coeff_add]; exact v.add_le _ _

theorem w651619 (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) :
    ∑ s ∈ (v454453 a b c).support, v ((v454453 a b c).coeff s) ≤ v c := by
  classical
  calc ∑ s ∈ (v454453 a b c).support, v ((v454453 a b c).coeff s)
      ≤ ∑ s ∈ {Finsupp.single 0 a + Finsupp.single 1 b}, v ((v454453 a b c).coeff s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (support_monomial_subset) (fun _ _ _ => v.nonneg _)
    _ = v c := by rw [Finset.sum_singleton, v454453, coeff_monomial, if_pos rfl]

theorem w534298 (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) (s : Fin 2 →₀ ℕ) :
    v ((v454453 a b c).coeff s) ≤ v c := by
  classical
  rw [v454453, coeff_monomial]
  split_ifs
  · exact le_rfl
  · rw [map_zero]; exact v.nonneg _

def v132881 : MvPolynomial (Fin 2) K :=
  v454453 6 0 (256 : K) + v454453 5 1 (-768) + v454453 4 2 1536 + v454453 3 3 (-1792) + v454453 2 4 1536 +
    v454453 1 5 (-768) + v454453 0 6 256

def w047994 : MvPolynomial (Fin 2) K :=
  v454453 4 2 (1 : K) + v454453 3 3 (-2) + v454453 2 4 1

def pp : Fin 2 → MvPolynomial (Fin 2) K := ![v132881, w047994]

theorem w002311 : ∀ i, (pp (K := K) i).IsHomogeneous 6 := by
  intro i
  fin_cases i
  · simp only [pp, Fin.zero_eta, Matrix.cons_val_zero, v132881]
    exact (((((((w970798 6 0 _).add (w970798 5 1 _)).add (w970798 4 2 _)).add
      (w970798 3 3 _)).add (w970798 2 4 _)).add (w970798 1 5 _)).add (w970798 0 6 _))
  · simp only [pp, Fin.mk_one, Matrix.cons_val_one, w047994]
    exact ((w970798 4 2 _).add (w970798 3 3 _)).add (w970798 2 4 _)

theorem w981103 (v : AbsoluteValue K ℝ) {p q : MvPolynomial (Fin 2) K} {A B : ℝ}
    (hp : ∑ s ∈ p.support, v (p.coeff s) ≤ A) (hq : ∑ s ∈ q.support, v (q.coeff s) ≤ B) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤ A + B :=
  (w744078 v p q).trans (add_le_add hp hq)

theorem w421235 (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (v454453 a b (n : K)).support, v ((v454453 a b (n : K)).coeff s) ≤ n :=
  (w651619 v a b _).trans (v.apply_nat_le_self n)

theorem w480594 (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (v454453 a b (-(n : K))).support, v ((v454453 a b (-(n : K))).coeff s) ≤ n :=
  (w651619 v a b _).trans (by rw [map_neg_eq_map]; exact v.apply_nat_le_self n)

theorem w361071 : (v132881 : MvPolynomial (Fin 2) K) =
    v454453 6 0 ((256 : ℕ) : K) + v454453 5 1 (-((768 : ℕ) : K)) + v454453 4 2 ((1536 : ℕ) : K) +
      v454453 3 3 (-((1792 : ℕ) : K)) + v454453 2 4 ((1536 : ℕ) : K) + v454453 1 5 (-((768 : ℕ) : K)) +
      v454453 0 6 ((256 : ℕ) : K) := by
  simp only [v132881, Nat.cast_ofNat]

theorem w457327 : (w047994 : MvPolynomial (Fin 2) K) =
    v454453 4 2 ((1 : ℕ) : K) + v454453 3 3 (-((2 : ℕ) : K)) + v454453 2 4 ((1 : ℕ) : K) := by
  simp only [w047994, Nat.cast_ofNat, Nat.cast_one]

theorem w410415 (v : AbsoluteValue K ℝ) (j : Fin 2) :
    ∑ s ∈ (pp (K := K) j).support, v ((pp j).coeff s) ≤ 6912 := by
  fin_cases j
  · show ∑ s ∈ (v132881 : MvPolynomial (Fin 2) K).support, v (v132881.coeff s) ≤ 6912
    rw [w361071]
    have := w981103 v (w981103 v (w981103 v (w981103 v (w981103 v (w981103 v
      (w421235 v 6 0 256) (w480594 v 5 1 768)) (w421235 v 4 2 1536))
      (w480594 v 3 3 1792)) (w421235 v 2 4 1536)) (w480594 v 1 5 768))
      (w421235 v 0 6 256)
    refine this.trans (le_of_eq ?_)
    norm_num
  · show ∑ s ∈ (w047994 : MvPolynomial (Fin 2) K).support, v (w047994.coeff s) ≤ 6912
    rw [w457327]
    have := w981103 v (w981103 v (w421235 v 4 2 1) (w480594 v 3 3 2))
      (w421235 v 2 4 1)
    refine this.trans ?_
    norm_num

theorem w575083 {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v) {p q : MvPolynomial (Fin 2) K}
    (hp : ∀ s, v (p.coeff s) ≤ 1) (hq : ∀ s, v (q.coeff s) ≤ 1) :
    ∀ s, v ((p + q).coeff s) ≤ 1 :=
  fun s => by rw [MvPolynomial.coeff_add]; exact (w573381 _ _).trans (max_le (hp s) (hq s))

theorem w906867 {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((v454453 a b (n : K)).coeff s) ≤ 1 :=
  fun s => (w534298 v a b _ s).trans (w573381.apply_natCast_le_one (by simp) (by simp))

theorem w363098 {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((v454453 a b (-(n : K))).coeff s) ≤ 1 :=
  fun s => (w534298 v a b _ s).trans (by rw [map_neg_eq_map]; exact w573381.apply_natCast_le_one (by simp) (by simp))

theorem w093926 {v : AbsoluteValue K ℝ} (w573381 : IsNonarchimedean v) (j : Fin 2) :
    ∀ s, v ((pp (K := K) j).coeff s) ≤ 1 := by
  fin_cases j
  · show ∀ s, v ((v132881 : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [w361071]
    exact w575083 w573381 (w575083 w573381 (w575083 w573381 (w575083 w573381 (w575083 w573381 (w575083 w573381
      (w906867 w573381 6 0 256) (w363098 w573381 5 1 768)) (w906867 w573381 4 2 1536))
      (w363098 w573381 3 3 1792)) (w906867 w573381 2 4 1536)) (w363098 w573381 1 5 768)) (w906867 w573381 0 6 256)
  · show ∀ s, v ((w047994 : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [w457327]
    exact w575083 w573381 (w575083 w573381 (w906867 w573381 4 2 1) (w363098 w573381 3 3 2)) (w906867 w573381 2 4 1)

theorem w014367 (L : Type*) [Field L] [NumberField L] :
    mulHeightBound (pp (K := L)) ≤ 6912 ^ totalWeight L := by
  rw [mulHeightBound_eq]
  have hn : ∏ᶠ v : nonarchAbsVal (K := L),
      ⨆ j, max (⨆ s : (pp (K := L) j).support, v.val ((pp j).coeff s)) 1 = 1 := by
    refine (finprod_congr (g := fun _ => (1 : ℝ)) fun v => ?_).trans finprod_one
    have w573381 := isNonarchimedean _ v.prop
    exact le_antisymm (ciSup_le fun j => max_le (Real.iSup_le (fun s => w093926 w573381 j s) zero_le_one)
      le_rfl) (Finite.le_ciSup_of_le 0 (le_max_right _ _))
  rw [hn, mul_one]
  calc (archAbsVal.map fun v ↦ ⨆ j, (AddMonoidAlgebra.coeff (pp (K := L) j)).sum
        (fun _ c ↦ v c)).prod
      ≤ (archAbsVal.map fun _ ↦ (6912 : ℝ)).prod :=
        Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ => Real.iSup_nonneg fun j => by
            rw [w362796]; exact Finset.sum_nonneg fun _ _ => v.nonneg _)
          (fun v _ => ciSup_le fun j => by rw [w362796]; exact w410415 v j)
    _ = 6912 ^ totalWeight L := by simp [totalWeight]

theorem w011926 (g : K) :
    (fun j => eval ![g, 1] (pp j)) = ![256 * (g ^ 2 - g + 1) ^ 3, g ^ 2 * (g - 1) ^ 2] := by
  funext j
  fin_cases j
  · simp [pp, v132881, w301295]; ring
  · simp [pp, w047994, w301295]; ring

theorem w961865 (L : Type*) [Field L] [NumberField L] (g : L) :
    logHeight₁ (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 + 6 * logHeight₁ g := by
  have h := logHeight_eval_le (w002311 (K := L)) ![g, 1]
  rw [w011926, ← logHeight₁_div_eq_logHeight, ← logHeight₁_eq_logHeight] at h
  have hm : max (mulHeightBound (pp (K := L))) 1 ≤ 6912 ^ totalWeight L :=
    max_le (w014367 L) (one_le_pow₀ (by norm_num))
  have hb : Real.log (max (mulHeightBound (pp (K := L))) 1) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 := by
    calc Real.log (max (mulHeightBound (pp (K := L))) 1) ≤ Real.log (6912 ^ totalWeight L) :=
          Real.log_le_log (by positivity) hm
      _ = _ := by rw [Real.log_pow, NumberField.totalWeight_eq_finrank]
  push_cast at h
  linarith

theorem w086549 (L : Type) [Field L] [NumberField L] (g : L) :
    v818239 (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤ 6 * v818239 g + Real.log 6912 := by
  have h := w961865 L g
  rw [w851098 L, w851098 L] at h
  have hd : (0 : ℝ) < Module.finrank ℚ L := by
    have := Module.finrank_pos (R := ℚ) (M := L); exact_mod_cast this
  refine le_of_mul_le_mul_left ?_ hd
  linarith

end

end w733392.G.w996529


namespace w733392.G

open NumberField IntermediateField

theorem w279424 : w442744 := by
  intro F _ _ t w846707 w038255
  by_cases hi : IsIntegral ℚ t
  · have : FiniteDimensional ℚ ℚ⟮t⟯ := adjoin.finiteDimensional hi
    have : NumberField ℚ⟮t⟯ := {}
    have hg : algebraMap ℚ⟮t⟯ F (AdjoinSimple.gen ℚ t) = t := AdjoinSimple.algebraMap_gen ℚ t
    have key := w996529.w086549 ℚ⟮t⟯ (AdjoinSimple.gen ℚ t)
    have e1 := w987207 ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F)
      (256 * (AdjoinSimple.gen ℚ t ^ 2 - AdjoinSimple.gen ℚ t + 1) ^ 3 /
        (AdjoinSimple.gen ℚ t ^ 2 * (AdjoinSimple.gen ℚ t - 1) ^ 2))
    have e2 := w987207 ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F) (AdjoinSimple.gen ℚ t)
    simp only [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, hg] at e1 e2
    rw [e1, e2]
    exact key
  · have h0 : v818239 t = 0 := by
      show absLogHeight₁ t = 0
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hi, Real.log_one]
    rw [h0, mul_zero, zero_add]
    set j := 256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2) with w882727
    by_cases hj : IsIntegral ℚ j
    · exfalso
      apply hi
      have : FiniteDimensional ℚ ℚ⟮j⟯ := adjoin.finiteDimensional hj
      have : Algebra.IsAlgebraic ℚ ℚ⟮j⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮j⟯
      have hden : t ^ 2 * (t - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ w846707) (pow_ne_zero _ (sub_ne_zero.mpr w038255))
      have hrel : j * (t ^ 2 * (t - 1) ^ 2) = 256 * (t ^ 2 - t + 1) ^ 3 := by
        rw [w882727]; exact div_mul_cancel₀ _ hden
      have halg : IsAlgebraic ℚ⟮j⟯ t := by
        refine ⟨Polynomial.C 256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
          Polynomial.C (AdjoinSimple.gen ℚ j) * (Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2), ?_, ?_⟩
        · intro h
          have h' := congrArg (Polynomial.eval 0) h
          norm_num at h'
        · simp only [map_sub, map_mul, map_pow, map_add, map_one, Polynomial.aeval_C,
            Polynomial.aeval_X, AdjoinSimple.algebraMap_gen, map_ofNat]
          linear_combination -hrel
      exact (halg.restrictScalars ℚ).isIntegral
    · show absLogHeight₁ j ≤ Real.log 6912
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hj, Real.log_one]
      exact Real.log_nonneg (by norm_num)

end w733392.G
