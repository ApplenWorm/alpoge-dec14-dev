import P.M50668

noncomputable section

namespace w439130.w824234.w287546

open MvPolynomial V.w052580 V.w618655 Module w351061

theorem w446874 (hL : w173926) {K : Type} [CommRing K] (Q : v107705) (a : K) (y : ℕ → K)
    (h1 : (Q.v187407 0).val (v189870 a y) ≠ 0) : Q.val (v189870 Polynomial.X fun i => Polynomial.C (y i)) ≠ 0 := by
  intro hq
  let w : ℕ → Polynomial K := v189870 Polynomial.X fun i => Polynomial.C (y i)
  change Q.val w = 0 at hq
  have hw : ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) ∘ w = v189870 a y := by
    funext i
    cases i <;> simp [w]
  have hd := w740108 hL (Polynomial.derivative' (R := K)) w {0} ?_ Q
  · rw [hq, map_zero, Finset.sum_singleton] at hd
    have h2 : (Q.v187407 0).val w = 0 := by simpa [w] using hd.symm
    have h3 := w820787 ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) w (Q.v187407 0)
    rw [h2, hw, map_zero] at h3
    exact h1 h3.symm
  · intro i hi
    cases i with
    | zero => simp at hi
    | succ i => simp [w]

theorem w400658 (P : Pair) (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.w667821 b)) {y : P.K}
    (h : y ∈ P.w667821 b) : P.w317210 b q y :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simpa using h⟩

variable {c : w838412} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (w573381 : c.v225906 N T η) (hT : ∀ i ∈ T, i < N)

include w573381 in
theorem w765717 : c.2.1.length - 1 + 1 = c.2.1.length := by
  have := w799936 w573381
  omega

abbrev v908891 (δ : Basis (Fin T.length) (w397363 c N T η) (Derivation ℚ (w397363 c N T η) (w397363 c N T η))) : Pair where
  K := w397363 c N T η
  M := c.2.1.length - 1
  x j := w074208 c N T η j
  x_zero := by
    show w074208 c N T η ((0 : Fin _) : ℕ) = 1
    rw [Fin.val_zero]
    exact Subtype.ext w573381.2.1
  x_ne b h := (w573381.2.2.2.1 b (by have := b.2; have := w799936 w573381; omega)).1 (congrArg Subtype.val h)
  w501751 := w641317 c N T η (w765717 w573381)
  n := T.length
  w107538 := δ
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

variable (δ : Basis (Fin T.length) (w397363 c N T η) (Derivation ℚ (w397363 c N T η) (w397363 c N T η)))
  (hδ : ∀ l a, δ l (w975244 w573381 hT a) = if l = a then 1 else 0)

theorem w787307 (b : Fin ((v908891 w573381 δ).M + 1)) (j : ℕ) :
    w074208 c N T η j / w074208 c N T η b ∈ (v908891 w573381 δ).w667821 b := by
  by_cases h : j < (v908891 w573381 δ).M + 1
  · exact Algebra.subset_adjoin ⟨⟨j, h⟩, rfl⟩
  · rw [w473345 c N T η (by have := w799936 w573381; have h2 : ¬ j < c.2.1.length - 1 + 1 := h; omega), zero_div]
    exact zero_mem _

include hδ in
theorem w910665 (hL : w173926) (w908336 : w520654) {i : ℕ} (hi : i < T.length + 1) :
    (v908891 w573381 δ).w248041 c.2.2.2.1 0 (w796404 c N T η i) := by
  apply w908336
  intro b q
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := w799936 w573381
    omega
  refine ⟨_, fun a => ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : w397363 c N T η)⁻¹ *
      (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => w074208 c N T η j / w074208 c N T η b),
    fun a k l => w074208 c N T η (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD l 0) /
      w074208 c N T η b, fun a => w400658 _ _ _ ?_, fun a k l => w400658 _ _ _ ?_,
    w438710 w573381 hT δ hδ hL hi hb⟩
  · refine mul_mem ?_ (w510790 _ _ (fun j => w787307 w573381 δ b j) _)
    have e : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : w397363 c N T η)⁻¹ =
        algebraMap ℚ (w397363 c N T η) ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℚ) + 1)⁻¹ := by
      simp
    rw [e]
    exact Subalgebra.algebraMap_mem _ _
  · exact w787307 w573381 δ b _

end w439130.w824234.w287546

