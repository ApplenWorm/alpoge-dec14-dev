import P.M19671

set_option autoImplicit false
noncomputable section
namespace w258468.w078525
open MvPolynomial IntermediateField Set
open w803620 (ht)
open w955610 (Over w874281)
section
variable {K τ τ' Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {γ γ' : Γ} {P Q : MvPolynomial τ K}
def w732326 (γ : Γ) (P : MvPolynomial τ K) : Prop := ∀ α, v (P.coeff α) ≤ γ
variable {v}
theorem w732326.mul (a : w732326 v γ P) (b : w732326 v γ' Q) : w732326 v (γ * γ') (P * Q) := fun α => by
  classical
  rw [coeff_mul]
  exact v.map_sum_le fun x _ => (v.map_mul _ _).trans_le (mul_le_mul' (a _) (b _))
theorem w732326.v454453 (α : τ →₀ ℕ) : w732326 v 1 (monomial α (1 : K)) := fun β => by
  classical
  rw [coeff_monomial]
  split_ifs <;> simp
theorem w732326.v078602 {J : Type} (s : Finset J) {P : J → MvPolynomial τ K} (h : ∀ j, w732326 v γ (P j)) : w732326 v γ (∑ j ∈ s, P j) := fun α => by
  rw [coeff_sum]
  exact v.map_sum_le fun j _ => h j α
theorem w732326.v227210 {J : Type} (s : Finset J) {P : J → MvPolynomial τ K} (h : ∀ j, w732326 v γ (P j)) : w732326 v (γ ^ s.card) (∏ j ∈ s, P j) := by
  induction s using Finset.cons_induction with
  | empty => exact (pow_zero γ).symm ▸ w732326.v454453 0
  | cons j s n ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    exact (h j).mul ih
theorem w732326.w876644 {f : τ → τ'} (i : f.Injective) (a : w732326 v γ P) : w732326 v γ (rename f P) := fun α => by
  by_cases h : (rename f P).coeff α = 0
  · rw [h, map_zero]
    exact zero_le
  · obtain ⟨β, rfl, -⟩ := coeff_rename_ne_zero f P α h
    rw [coeff_rename_mapDomain f i]
    exact a β
end
theorem up {K L ι : Type} [Field K] [Field L] [Fintype ι] (s : K →+* L) (y : ι → K) (O : ValuationSubring L) {a : K} {c : ℕ}
    (h : (O.comap s).valuation a ≤ ht y (O.comap s) ^ c) : O.valuation (s a) ≤ ht (s ∘ y) O ^ c := by
  obtain ⟨b, e, l⟩ : ∃ b, ht y (O.comap s) ≤ (O.comap s).valuation b ∧ O.valuation (s b) ≤ ht (s ∘ y) O := by
    rcases le_or_gt (w874281 (O.comap s) y) 1 with l | l
    · exact ⟨1, by rw [map_one]; exact max_le le_rfl l, by rw [map_one, map_one]; exact le_max_left _ _⟩
    · obtain ⟨i, -, e⟩ := (Finset.le_sup_iff (bot_le.trans_lt l)).1 (le_refl (w874281 (O.comap s) y))
      exact ⟨y i, max_le (l.le.trans e) e, le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (s (y i))) (Finset.mem_univ i))⟩
  obtain ⟨u, rfl⟩ := ((O.comap s).valuation_le_iff a (b ^ c)).1 (h.trans ((pow_le_pow_left' e c).trans_eq (map_pow _ _ _).symm))
  rw [map_mul, map_mul, map_pow, map_pow]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 u.2)).trans (pow_le_pow_left' l c)

section
variable {k K L ι τ ν J : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Fintype ι] (y' : ι → L) (t : ν → k)
omit [Fintype ι] in
theorem e2 (q : MvPolynomial ι k) : w445233 y' (w582664 (τ := τ) t (rename (.inr ∘ .inl) q)) = C (aeval y' q) := by
  unfold w445233 w582664
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X _ _ a => simp only [map_mul, a]; simp
omit [Fintype ι] in
theorem w694113 (q : MvPolynomial (τ ⊕ ν) k) : w445233 y' (w582664 t (rename (Sum.map id .inr) q)) = aeval (Sum.elim X fun j => C (algebraMap k L (t j))) (map (algebraMap k L) q) := by
  unfold w445233 w582664
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ a b => simp only [map_add, a, b]
  | mul_X _ i a => simp only [map_mul, a]; cases i <;> simp
theorem v560712 [Fintype ν] (S : Finset J) (s : J → K →+* L) {μ : ν → MvPolynomial τ K} (h : ∀ j, (μ j).totalDegree ≤ 1) :
    (∏ i ∈ S, map (s i) (∑ j, X (.inr j) * rename .inl (μ j) : MvPolynomial (τ ⊕ ν) K)).totalDegree ≤ S.card * 2 := by
  have a : ∀ i (G : MvPolynomial (τ ⊕ ν) K), (map (s i) G).totalDegree ≤ G.totalDegree := fun i G => Finset.sup_mono (support_map_subset _ _)
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ 2 fun i _ => (a i _).trans (totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_))
  rw [totalDegree_X]
  exact Nat.add_le_add_left ((totalDegree_rename_le _ _).trans (h j)) 1
theorem v720774 [Fintype ν] (y : ι → K) (s : K →+* L) (O : ValuationSubring L) {μ : ν → MvPolynomial τ K} {c : ℕ} (h : ∀ j, w902116 (O.comap s) (μ j) ≤ ht y (O.comap s) ^ c) :
    w732326 O.valuation (ht (s ∘ y) O ^ c) (map s (∑ j, X (.inr j) * rename .inl (μ j) : MvPolynomial (τ ⊕ ν) K)) := by
  simp only [map_sum, map_mul, map_X, map_rename]
  refine w732326.v078602 _ fun j => ?_
  rw [← one_mul (ht (s ∘ y) O ^ c)]
  rw [X]
  refine w732326.mul (w732326.v454453 _) (w732326.w876644 Sum.inl_injective fun β => ?_)
  rw [coeff_map]
  refine up _ y O (le_trans ?_ (h j))
  by_cases m : β ∈ (μ j).support
  · exact Finset.le_sup (f := fun α => (O.comap s).valuation ((μ j).coeff α)) m
  · rw [notMem_support_iff.1 m, map_zero]
    exact zero_le
theorem v537254 (w589699 : w258468.w736967) [CharZero k] [Nonempty ι] [Fintype ν] (S : Finset J) {y : ι → K} (hy : AlgebraicIndependent k y') (s : J → K →+* L)
    (sk : ∀ j a, s j (algebraMap k K a) = algebraMap k L a) (w419095 : ∀ j, s j ∘ y = y') {μ : ν → MvPolynomial τ K} {c n : ℕ}
    (h : ∀ j, (μ j).totalDegree ≤ 1 ∧ ∀ O, Over k O → w902116 O (μ j) ≤ ht y O ^ c) (cd : S.card ≤ n)
    (mem : ∀ (G : MvPolynomial (τ ⊕ ν) K) α, (∏ j ∈ S, map (s j) G).coeff α ∈ adjoin k (range y')) :
    ∃ N : MvPolynomial (τ ⊕ ι ⊕ ν) k, N.totalDegree ≤ (c + 2) * n ∧ ∀ t : ν → k, ∏ i ∈ S, map (s i) (∑ j, t j • μ j) = w445233 y' (w582664 t N) := by
  obtain ⟨G, hG⟩ : ∃ G : MvPolynomial (τ ⊕ ν) K, G = ∑ j, X (.inr j) * rename .inl (μ j) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ j ∈ S, map (s j) G := ⟨_, rfl⟩
  have d1 : W.totalDegree ≤ 2 * n := by
    rw [hW, hG]
    exact (v560712 S s fun j => (h j).1).trans (by omega)
  have d2 : ∀ α, ∃ p : MvPolynomial ι k, W.coeff α = aeval y' p ∧ p.totalDegree + 0 ≤ c * n := fun α => by
    by_cases z : W.coeff α = 0
    · exact ⟨0, z.trans (map_zero _).symm, by simp⟩
    refine w589699 k L ι y' hy _ (by rw [hW]; exact mem G α) z _ 0 fun O o => ?_
    rw [pow_zero, mul_one, hW, pow_mul]
    refine (w732326.v227210 _ (fun i => ?_) α).trans (pow_le_pow_right' (one_le_pow_of_one_le' (show 1 ≤ ht y' O from le_max_left _ _) c) cd)
    rw [hG, ← w419095 i]
    exact v720774 y _ O fun j => (h j).2 _ fun a => ValuationSubring.mem_comap.2 (by rw [sk]; exact o.1 a)
  choose p hp dp using d2
  refine ⟨∑ α ∈ W.support, rename (.inr ∘ .inl) (p α) * rename (Sum.map id .inr) (monomial α 1), totalDegree_finsetSum_le fun α m => (totalDegree_mul _ _).trans ?_, fun t => ?_⟩
  · rw [add_mul]
    exact add_le_add ((totalDegree_rename_le _ _).trans (dp α)) ((totalDegree_rename_le _ _).trans ((totalDegree_monomial α one_ne_zero).trans_le ((le_totalDegree m).trans d1)))
  have e1 : ∏ i ∈ S, map (s i) (∑ j, t j • μ j) = aeval (Sum.elim X fun j => C (algebraMap k L (t j))) W := by
    rw [hW, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hG, map_sum, map_mul, map_X, map_rename, aeval_X, aeval_rename, Sum.elim_inr, Sum.elim_comp_inl, aeval_X_left_apply, Algebra.smul_def, MvPolynomial.algebraMap_apply, map_C, sk]
  have e2 := e2 (τ := τ) y' t
  have w694113 := w694113 (τ := τ) y' t
  unfold w445233 w582664 at e2 w694113 ⊢
  simp only [map_sum _ _ W.support, map_mul, e2, w694113, ← hp, map_monomial, map_one]
  rw [e1, congrArg (aeval _) W.as_sum, map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [C_mul', ← map_smul, smul_monomial, smul_eq_mul, mul_one]
end

theorem w432474 (w879383 : w258468.w412568) (w589699 : w258468.w736967) : w258468.w195365 := by
  intro k K _ _ _ _ fg ι _ _ ac ne τ y hy ν _ μ c h
  have : Algebra.EssFiniteType k K := fg_top_iff.1 fg
  have := hy.isAlgebraic_field
  have : Algebra.EssFiniteType (adjoin k (range y)) K := .of_comp k _ K
  have : Module.Finite (adjoin k (range y)) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have mem := fun G => (w879383 k K fg ι ac ne (τ ⊕ ν) y hy G).1
  simp only [v558972, finprod_eq_prod_of_fintype] at mem ⊢
  exact v537254 (algebraMap K (AlgebraicClosure K) ∘ y) w589699 Finset.univ (hy.1.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K _).injective)
    (fun s : K →ₐ[adjoin k (range y)] AlgebraicClosure K => s.toRingHom) (fun s => (s.restrictScalars k).commutes) (fun s => funext fun i => s.commutes ⟨y i, subset_adjoin k _ ⟨i, rfl⟩⟩) h
    (Nat.card_eq_fintype_card.symm.trans_le (card_algHom_le_finrank (adjoin k (range y)) K (AlgebraicClosure K))) mem
end w258468.w078525
