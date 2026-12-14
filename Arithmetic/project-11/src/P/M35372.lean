import P.M27105
import P.M80029

noncomputable section

namespace w403962.w897473

open NumberField Polynomial Module w357961 w439130 w439130.D

section
variable {F : Type} [Field F] [NumberField F]

private theorem w464105 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

private theorem w203461 (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : |(j₁ : ℝ) - j₂| < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      simp
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have w747348 : j₁ < j₂ + 1 := by exact_mod_cast (by linarith : (j₁ : ℝ) < j₂ + 1)
  have w583709 : j₂ < j₁ + 1 := by exact_mod_cast (by linarith : (j₂ : ℝ) < j₁ + 1)
  omega

theorem w083346 (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1)
  set B₁ := Finset.univ.biUnion fun w : InfinitePlace F => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F :=
    (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => w203461 w u S).trans <| by
      simpa using w464105 (F := F)
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) fun _ _ _ _ h => ?_
    · simpa [B₂, mem_roots hq] using (Finset.mem_filter.1 hj).2
    · simpa using h
  obtain ⟨j, w839087, w496850⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) <| by
    rw [Finset.card_range]
    exact (Finset.card_union_le _ _).trans_lt (by omega)
  rw [Finset.mem_union, not_or] at w496850
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 w839087),
    fun h0 => w496850.2 (Finset.mem_filter.2 ⟨w839087, h0⟩), fun w => not_lt.1 fun hlt => ?_⟩
  exact w496850.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨w839087, hlt⟩⟩)

theorem w924048 {a N d : ℕ} (hd : finrank ℚ F = d)
    {w452882 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : w603371 a N w452882) {L : ℝ} (hL : 0 ≤ L)
    (w932139 : ∀ i e, Real.log (max 1 (house (((w452882.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative w452882).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (w254759 : MvPolynomial.eval ![0, 1] (v163401 (w569867 w452882) (derivative (w569867 w452882))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (v163401 (w569867 w452882) (derivative (w569867 w452882))) =
      0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : w351061.ht t ≤ w579948 a N d * (1 + L) +
      Real.log 2 := by
  have w428092 : MvPolynomial.map (algebraMap (𝓞 F) F) (w357832 w452882 (derivative w452882)) =
      v163401 (w569867 w452882) (derivative (w569867 w452882)) := by
    rw [derivative_map]
    exact w403962.w662468 (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative w452882)
  have w023467 := w560924 (w173215 hG)
  have hh : (w357832 w452882 (derivative w452882)).IsHomogeneous (N * (a * (N - 1))) :=
    w366945 RingOfIntegers.coe_injective (by rw [w428092]; exact w023467)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (w357832 w452882 (derivative w452882))
  have w462405 : Polynomial.aeval t P = 0 := by rw [w313900, w428092]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply w254759
    rw [w199869 w023467, ← w428092, ← w582037, coeff_map]
    exact (congrArg (algebraMap (𝓞 F) F) h0).trans (map_zero _)
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h => htop (by rw [h, coeff_zero])
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t w462405)
  rw [Algebra.smul_def] at hy
  have hlc : v896959.w168457 P.leadingCoeff ≤ w579948 a N d * (1 + L) := by
    obtain h | ⟨e, he⟩ := w314758 hh P.natDegree
    · exact absurd h hc0
    · unfold v896959.w168457
      rw [leadingCoeff, show P.coeff P.natDegree = _ from he]
      exact w196766 a N d F hd w452882 (derivative w452882) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.natDegree_eq]; omega))
        (fun i => (w710145 hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) w932139 hDL e
  linarith [w382617 hc0 hy hw]

end

end w403962.w897473
