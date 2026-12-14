module
public import P.M88140

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k L : Type} [Field k] [Field L] [Algebra k L] {x y : L} {G : k[X][Y]}

private theorem w783999 {K ι : Type} [Field K] [IsAlgClosed K]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (g : K[X]) :
    (aeval M g).det = resultant M.charpoly g (Fintype.card ι) g.natDegree := by
  have hf : M.charpoly.natDegree ≤ Fintype.card ι := (Matrix.charpoly_natDegree_eq_dim M).le
  have hmul : ∀ g₁ g₂ : K[X], g₁ ≠ 0 → g₂ ≠ 0 →
      (aeval M g₁).det = resultant M.charpoly g₁ (Fintype.card ι) g₁.natDegree →
      (aeval M g₂).det = resultant M.charpoly g₂ (Fintype.card ι) g₂.natDegree →
      (aeval M (g₁ * g₂)).det =
        resultant M.charpoly (g₁ * g₂) (Fintype.card ι) (g₁ * g₂).natDegree := by
    intro g₁ g₂ h₁ h₂ e₁ e₂
    rw [natDegree_mul h₁ h₂, resultant_mul_right _ _ _ _ hf, map_mul, Matrix.det_mul, e₁, e₂]
  have w728137 : ∀ s : Multiset K, (aeval M (s.map (X - C ·)).prod).det =
      resultant M.charpoly (s.map (X - C ·)).prod (Fintype.card ι)
        (s.map (X - C ·)).prod.natDegree := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons b s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine hmul _ _ (X_sub_C_ne_zero b) (monic_multiset_prod_of_monic _ _
        fun c _ => monic_X_sub_C c).ne_zero ?_ ih
      rw [natDegree_X_sub_C, resultant_X_sub_C_right _ _ _ hf, Matrix.eval_charpoly, map_sub,
        aeval_X, aeval_C, ← neg_sub, Matrix.det_neg]
      rfl
  by_cases hg : g = 0
  · subst hg
    have h0 := Matrix.det_smul (1 : Matrix ι ι K) 0
    rw [zero_smul, Matrix.det_one, mul_one] at h0
    simpa using h0
  rw [(IsAlgClosed.splits g).eq_prod_roots, natDegree_C_mul (leadingCoeff_ne_zero.2 hg),
    resultant_C_mul_right, ← smul_eq_C_mul, map_smul, Matrix.det_smul, w728137]

private theorem w535974 {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (g : K[X]) {m : ℕ} (hg : g.natDegree ≤ m) :
    (aeval M g).det = resultant M.charpoly g (Fintype.card ι) m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hg
  have h1 : M.charpoly.coeff (Fintype.card ι) = 1 := by
    rw [← Matrix.charpoly_natDegree_eq_dim M]
    exact (Matrix.charpoly_monic M).coeff_natDegree
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, h1, one_pow, one_mul]
  let φ := algebraMap K (AlgebraicClosure K)
  apply φ.injective
  rw [RingHom.map_det, ← resultant_map_map, ← Matrix.charpoly_map, ← natDegree_map φ,
    ← w783999]
  congr 1
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  ext c i j
  by_cases hij : i = j <;> simp [φ, Matrix.algebraMap_matrix_apply, hij]

private theorem w737863 {K L : Type} [Field K] [Field L] [Algebra K L]
    (pb : PowerBasis K L) (g : K[X]) {m : ℕ} (hg : g.natDegree ≤ m) :
    resultant (minpoly K pb.gen) g pb.dim m = Algebra.norm K (aeval pb.gen g) := by
  rw [Algebra.norm_eq_matrix_det pb.basis, ← aeval_algHom_apply, w535974 _ _ hg,
    charpoly_leftMulMatrix, Fintype.card_fin]

theorem w309741.w842894 (h : w309741 x y G) (u : k[X][Y]) {m : ℕ}
    (hm : u.natDegree ≤ m) :
    aeval (AdjoinSimple.gen k x) (resultant G u G.natDegree m) =
      Algebra.norm k⟮x⟯ (aevalAeval x y u) := by
  obtain ⟨pb, hgen, hdim⟩ := h.w722859
  have hφ : aeval (AdjoinSimple.gen k x) (resultant G u G.natDegree m) =
      (aeval (AdjoinSimple.gen k x) : k[X] →ₐ[k] k⟮x⟯).toRingHom (resultant G u G.natDegree m) :=
    rfl
  rw [hφ, ← resultant_map_map, ← h.v980292, ← w010648, ← hgen, ← hdim,
    w737863 pb _ (natDegree_map_le.trans hm)]

theorem w309741.w912703 (h : w309741 x y G) {P Q : v921748 k L} {a : k}
    (hP : P.1 (x - algebraMap k L a) < 1) (hQ : Q.1 (x - algebraMap k L a) < 1)
    (hN : P.1 (aeval x (w650994 G.natDegree G)) = 1) : w966096 x y G Q := by
  set N := w650994 G.natDegree G
  have w752278 : ∀ R : v921748 k L, R.1 (x - algebraMap k L a) < 1 →
      R.1 x ≤ 1 ∧ R.1 (aeval x N - algebraMap k L (N.eval a)) < 1 := by
    intro R hR
    have hc : R.1 (algebraMap k L a) ≤ 1 := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · exact (R.2.2 a ha).le
    have hx : R.1 x ≤ 1 := by
      rw [← sub_add_cancel x (algebraMap k L a)]
      exact (R.1.map_add _ _).trans (max_le hR.le hc)
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (by simp : (N - C (N.eval a)).IsRoot a)
    have hq' : aeval x N - algebraMap k L (N.eval a) = (x - algebraMap k L a) * aeval x q := by
      simpa using congrArg (aeval x) hq
    have w094685 : R.1 (aeval x q) ≤ 1 := by
      simpa using w090161 R hx
        (w001267 R h.monic h.aeval_eq_zero hx) (C q)
    refine ⟨hx, ?_⟩
    rw [hq', map_mul]
    exact (mul_le_of_le_one_right' w094685).trans_lt hR
  obtain ⟨-, hPs⟩ := w752278 P hP
  obtain ⟨hxQ, hQs⟩ := w752278 Q hQ
  have w984532 : N.eval a ≠ 0 := by
    intro h0
    rw [h0, map_zero, sub_zero, hN] at hPs
    exact lt_irrefl _ hPs
  have hc := Q.2.2 _ w984532
  refine h.w870109 hxQ ?_
  rw [← sub_add_cancel (aeval x N) (algebraMap k L (N.eval a)),
    Valuation.map_add_eq_of_lt_right _ (hQs.trans_eq hc.symm), hc]

end w439130.w250134
