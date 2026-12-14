import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w388002

open MvPolynomial

variable {A : Type} [CommRing A] {n : ℕ}

noncomputable def w385514 (q : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1 + 1)) A →ₐ[A] MvPolynomial (Fin (n + 1)) A :=
  aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) A) MvPolynomial.X q)

theorem w146396 (q : MvPolynomial (Fin (n + 1)) A) (s : MvPolynomial (Fin (n + 1)) A) :
    w385514 q (rename Fin.castSucc s) = s := by
  rw [w385514, aeval_rename]
  have h : (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) A) MvPolynomial.X q ∘
      Fin.castSucc) = MvPolynomial.X := by
    funext i; simp
  rw [h, aeval_X_left_apply]

theorem w014155 (q : MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1 + 1)) A) :
    pderiv j (w385514 q p) = w385514 q (pderiv j.castSucc p) +
      w385514 q (pderiv (Fin.last _) p) * pderiv j q := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [w385514]
  | add p r hp hr => simp only [map_add, hp, hr]; ring
  | mul_X p i h =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, h]
    induction i using Fin.lastCases with
    | last =>
      simp [w385514]
      ring
    | cast k =>
      simp [w385514, pderiv_X, Pi.single_apply]
      ring

theorem w987224 (s : MvPolynomial (Fin (n + 1)) A) :
    pderiv (Fin.last (n + 1)) (rename Fin.castSucc s) = 0 := by
  classical
  induction s using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i h => simp [h, pderiv_X_of_ne (Fin.castSucc_lt_last i).ne]

noncomputable def v919740 (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (q : MvPolynomial (Fin (n + 1)) A) : Fin (n + 1) → MvPolynomial (Fin (n + 1 + 1)) A :=
  Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1 + 1)) A) (fun k => rename Fin.castSucc (f k))
    (MvPolynomial.X (Fin.last _) - rename Fin.castSucc q)

theorem w197053 (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (q : MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1 + 1)) A) :
    w385514 q (w094155 (v919740 f q) p) = w094155 f (w385514 q p) := by
  classical
  set M := (w385514 q).toRingHom.mapMatrix
    (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p (v919740 f q) i)) with hM
  have w557112 : w385514 q (w094155 (v919740 f q) p) = M.det := by
    rw [w094155, hM, ← RingHom.map_det]; rfl
  have hl : Fin.natAdd (n + 1) (0 : Fin 1) = Fin.last (n + 1) := rfl
  have hc : ∀ i : Fin (n + 1), Fin.castAdd 1 i = i.castSucc := fun _ => rfl
  have hlast : Fin.cons (α := fun _ => MvPolynomial (Fin (n + 1 + 1)) A) p (v919740 f q)
      (Fin.last (n + 1)) = MvPolynomial.X (Fin.last _) - rename Fin.castSucc q := by
    rw [← Fin.succ_last, Fin.cons_succ]; simp [v919740]
  have hrel : ∀ k : Fin n, Fin.cons (α := fun _ => MvPolynomial (Fin (n + 1 + 1)) A) p (v919740 f q)
      k.castSucc.succ = rename Fin.castSucc (f k) := by
    intro k; rw [Fin.cons_succ]; simp [v919740]
  have hC : ∀ j : Fin (n + 1), M (Fin.last (n + 1)) j.castSucc = - pderiv j q := by
    intro j
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hlast, map_sub,
      pderiv_X_of_ne (Fin.castSucc_lt_last j).ne', pderiv_rename (Fin.castSucc_injective _)]
    simp [w146396]
  have hD : M (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 := by
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hlast, map_sub,
      pderiv_X_self, w987224]
    simp
  rw [w557112, ← Matrix.det_submatrix_equiv_self finSumFinEquiv M,
    ← Matrix.fromBlocks_toBlocks (M.submatrix finSumFinEquiv finSumFinEquiv)]
  have w209487 : (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ = 1 := by
    refine Matrix.ext fun a b => ?_
    fin_cases a; fin_cases b
    simpa [Matrix.toBlocks₂₂, hl] using hD
  rw [w209487, Matrix.det_fromBlocks_one₂₂, w094155]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, Fin.sum_univ_one, hl, hc, hC]
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.castSucc_zero, Fin.cons_zero, w014155, hM, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply]
    simp
  | succ k =>
    simp only [← Fin.succ_castSucc, hrel, Fin.cons_succ, hM, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply]
    simp [pderiv_rename (Fin.castSucc_injective _), w987224, w146396]

theorem w664407 {B : Type} [CommRing B] [Algebra A B] (x : Fin (n + 1) → B) (b : B)
    (q : MvPolynomial (Fin (n + 1)) A) (hq : aeval x q = b) :
    aeval (R := A) (Fin.snoc (α := fun _ => B) x b) = (aeval x).comp (w385514 q) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  induction i using Fin.lastCases with
  | last => simp [w385514, hq]
  | cast k => simp [w385514]

theorem w376201 {B : Type} [CommRing B] [Algebra A B]
    (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) (b : B) :
    Ideal.span (Set.range (v919740 P.relation (P.σ b))) =
      RingHom.ker (aeval (R := A) (Fin.snoc (α := fun _ => B) P.val b)) := by
  have hq : aeval P.val (P.σ b) = b := P.aeval_val_σ b
  have hφ := w664407 P.val b (P.σ b) hq
  set I := Ideal.span (Set.range (v919740 P.relation (P.σ b))) with hI
  have hmem : ∀ k, v919740 P.relation (P.σ b) k ∈ I := fun k => Ideal.subset_span ⟨k, rfl⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, hφ, AlgHom.comp_apply]
    induction k using Fin.lastCases with
    | last =>
      simp only [v919740, Fin.snoc_last, map_sub, w146396]
      simp [w385514, hq]
    | cast k => simp [v919740, w146396]
  · intro p hp
    rw [RingHom.mem_ker, hφ, AlgHom.comp_apply] at hp
    have h1 : w385514 (P.σ b) p ∈ Ideal.span (Set.range P.relation) := by
      rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker]
      exact hp
    have h2 : Ideal.span (Set.range P.relation) ≤ I.comap (rename Fin.castSucc) := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      simpa [v919740] using hmem k.castSucc
    have hcomp : (Ideal.Quotient.mkₐ A I).comp ((rename Fin.castSucc).comp (w385514 (P.σ b))) =
        Ideal.Quotient.mkₐ A I := by
      refine MvPolynomial.algHom_ext fun i => ?_
      induction i using Fin.lastCases with
      | last =>
        simp only [AlgHom.comp_apply, w385514, aeval_X, Fin.snoc_last, Ideal.Quotient.mkₐ_eq_mk]
        rw [Ideal.Quotient.eq, ← neg_sub, neg_mem_iff]
        simpa [v919740] using hmem (Fin.last n)
      | cast k => simp [w385514]
    have h3 : p - rename Fin.castSucc (w385514 (P.σ b) p) ∈ I := by
      rw [← Ideal.Quotient.eq]
      simpa using (DFunLike.congr_fun hcomp p).symm
    simpa using I.add_mem h3 (h2 h1)

noncomputable def v973109 {B : Type} [CommRing B] [Algebra A B]
    (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) (b : B) :
    Algebra.Presentation A B (Fin (n + 1 + 1)) (Fin (n + 1)) where
  toGenerators := Algebra.Generators.ofSurjective (Fin.snoc (α := fun _ => B) P.val b) (by
    intro s
    refine ⟨rename Fin.castSucc (P.σ s), ?_⟩
    simp [aeval_rename, Function.comp_def])
  relation := v919740 P.relation (P.σ b)
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val]
    exact w376201 P b

end w388002

theorem w431475 : w710192 := by
  intro _ A B _ _ _ δ n x b hx
  obtain ⟨P, hPx, hP⟩ := hx
  have w107972 : (w388002.v973109 P b).val = Fin.snoc (α := fun _ => B) P.val b := rfl
  have hrel : (w388002.v973109 P b).relation =
      w388002.v919740 P.relation (P.σ b) := rfl
  refine ⟨w388002.v973109 P b, by rw [w107972, hPx], fun p => ?_⟩
  rw [w107972, hrel, w388002.w664407 P.val b _ (P.aeval_val_σ b), AlgHom.comp_apply,
    AlgHom.comp_apply, w388002.w197053, hP]

end w439130.w285463.v861911
