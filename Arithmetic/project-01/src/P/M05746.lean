import Mathlib

set_option autoImplicit false
namespace w858682.P.w207268
open MvPolynomial Matrix Submodule Set
open Ideal.Quotient (mk)
variable {Ω L σ ι ι' : Type} [Field Ω] [Field L] [Algebra Ω L] {I : Ideal (MvPolynomial σ Ω)} {x : σ → L} {d r m : ℕ}

def w482155 (m : ℕ) (B : Matrix ι ι Ω) : Matrix (Fin m → ι) (Fin m → ι) Ω := of fun J T => ∏ i, B (J i) (T i)
variable [Fintype ι] [Fintype ι']
theorem w301422 [DecidableEq ι] {B : Matrix ι ι Ω} (h : B.det ≠ 0) : (w482155 m B).det ≠ 0 :=
  det_ne_zero_of_right_inverse (B := w482155 m B⁻¹) (Matrix.ext fun J T => by
    simp only [mul_apply, w482155, of_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun i l => B (J i) l * B⁻¹ l (T i)]
    simp only [← mul_apply, mul_nonsing_inv _ h.isUnit, one_apply, Fintype.prod_boole, funext_iff]
    congr)
theorem w024362 (B : Matrix ι ι Ω) (q : Fin m → ι → L) (J : Fin m → ι) :
    ((w482155 m B).map (algebraMap Ω L) *ᵥ fun T => ∏ i, q i (T i)) J = ∏ i, ∑ l, B (J i) l • q i l := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [mulVec, dotProduct, w482155, map_apply, of_apply, map_prod, Algebra.smul_def, Finset.prod_mul_distrib]
theorem w128421 {u u' : Fin r → L} (h : LinearIndependent Ω u) (l : span Ω (range u) ≤ span Ω (range u')) :
    ∃ B : Matrix (Fin r) (Fin r) Ω, B.det ≠ 0 ∧ ∀ a, u a = ∑ b, B a b • u' b := by
  choose B e using fun a => (mem_span_range_iff_exists_fun Ω).1 (l (subset_span ⟨a, rfl⟩))
  refine ⟨of B, fun z => ?_, fun a => (e a).symm⟩
  obtain ⟨c, c0, p⟩ := exists_vecMul_eq_zero_iff.2 z
  refine c0 (funext (Fintype.linearIndependent_iff.1 h c ?_))
  simp only [← e, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun b _ => by rw [← Finset.sum_smul, show ∑ a, c a * B a b = 0 from congrFun p b, zero_smul]
omit [Fintype ι] in
theorem w764216 {f : ι → L} {g : ι' → L} (h : span Ω (range f) ≤ span Ω (range g)) :
    span Ω (range fun p : σ × ι => x p.1 * f p.2) ≤ span Ω (range fun p : σ × ι' => x p.1 * g p.2) :=
  span_le.2 (range_subset_iff.2 fun p => by
    obtain ⟨c, e⟩ := (mem_span_range_iff_exists_fun Ω).1 (h (subset_span ⟨p.2, rfl⟩))
    rw [← e, Finset.mul_sum]
    exact sum_mem fun l _ => (mul_smul_comm (c l) (x p.1) (g l)).symm ▸ smul_mem _ _ (subset_span ⟨(p.1, l), rfl⟩))
theorem v840495 {f : ι → MvPolynomial σ Ω} (h : ∀ i, (f i).IsHomogeneous d) (c : ι → Ω) : (∑ i, c i • f i).IsHomogeneous d :=
  (homogeneousSubmodule σ Ω d).sum_mem fun i _ => smul_mem _ _ (h i)
theorem w361913 [Fintype σ] {f : ι → MvPolynomial σ Ω} (h : ∀ i, (f i).IsHomogeneous d) (l : LinearIndependent Ω fun i => mk I (f i)) :
    Fintype.card ι ≤ (d + 1) ^ Fintype.card σ := by
  classical
  have := (Fintype.linearIndependent_iff (R := Ω) (v := fun i (μ : σ → Fin (d + 1)) =>
    (f i).coeff (Finsupp.equivFunOnFinite.symm fun s => μ s))).2 fun c e => Fintype.linearIndependent_iff.1
      (l.of_comp (Ideal.Quotient.mkₐ Ω I).toLinearMap) c (MvPolynomial.ext _ _ fun α => by
        by_cases z : α.degree = d
        · simpa [coeff_sum] using congrFun e fun s => ⟨α s, Nat.lt_succ_of_le ((Finsupp.le_degree s α).trans z.le)⟩
        · exact (v840495 h c).coeff_eq_zero z)
  simpa using this.fintype_card_le_finrank
theorem w575453 {k : Type} [Field k] [Algebra k Ω] [Algebra k L] [IsScalarTower k Ω L] [Fintype σ] (β : ι → Ω) {e : σ} (h : x e = 1)
    {p : MvPolynomial (ι ⊕ σ) k} (l : p.totalDegree ≤ d) : ∃ P : MvPolynomial σ Ω, P.IsHomogeneous d ∧
      (∀ α, ∃ q : MvPolynomial ι k, q.totalDegree ≤ d ∧ P.coeff α = aeval β q) ∧ aeval x P = aeval (Sum.elim (algebraMap Ω L ∘ β) x) p := by
  classical
  let a := fun μ : ι ⊕ σ →₀ ℕ => Finsupp.equivFunOnFinite.symm (fun s => μ (.inr s)) + Finsupp.single e (d - ∑ s, μ (.inr s))
  let q := fun μ : ι ⊕ σ →₀ ℕ => monomial (Finsupp.equivFunOnFinite.symm fun s => μ (.inl s)) (p.coeff μ)
  have b : ∀ μ ∈ p.support, ∑ s, μ (.inl s) + ∑ s, μ (.inr s) ≤ d := fun μ u => by
    have := (le_totalDegree u).trans l
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type] at this
  refine ⟨∑ μ ∈ p.support, monomial (a μ) (aeval β (q μ)), .sum _ _ _ fun μ u => isHomogeneous_monomial _ ?_, fun α =>
    ⟨∑ μ ∈ p.support, if a μ = α then q μ else 0, totalDegree_finsetSum_le fun μ u => ?_, ?_⟩, ?_⟩
  · have := b μ u
    rw [map_add, Finsupp.degree_single, Finsupp.degree_eq_sum]
    exact Nat.add_sub_cancel' (le_of_add_le_right this)
  · split_ifs
    · exact (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le (le_of_add_le_left (b μ u)))
    · exact d.zero_le
  · simp only [coeff_sum, coeff_monomial, map_sum, apply_ite (aeval β), map_zero]
  · conv_rhs => rw [p.as_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [a, q, aeval_monomial, Finsupp.prod_add_index' (fun s => pow_zero (x s)) fun s => pow_add (x s),
      Finsupp.prod_single_index (h := fun s n => x s ^ n) (pow_zero _), h, one_pow, mul_one]
    simp [Finsupp.prod_pow, ← IsScalarTower.algebraMap_apply, mul_assoc]

omit [Fintype ι] in
theorem drop {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [Algebra Ω A] [Algebra Ω B] (ψ : A →ₐ[Ω] B) {a : ι → A} {h : A}
    (i : AlgebraicIndependent Ω (ψ ∘ a)) (n : h ≠ 0) (z : ψ h = 0) : AlgebraicIndependent Ω fun o : Option ι => o.elim h a :=
  ((AlgebraicIndependent.of_comp ψ i).option_iff_transcendental h).2 fun u => by
    obtain ⟨⟨r, m⟩, w575353, c, e⟩ := u.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero n)
    obtain ⟨p, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval Ω a).le m
    obtain rfl := i.eq_zero_of_aeval_eq_zero p ((comp_aeval_apply a ψ p).symm.trans ((congrArg ψ e).trans (by rw [map_mul, z, zero_mul])))
    exact w575353 (Subtype.ext (map_zero _))
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w658563 [I.IsPrime] (t : Algebra.trdeg Ω (MvPolynomial σ Ω ⧸ I) = (d + 1 : ℕ)) (t' : Algebra.trdeg Ω (IntermediateField.adjoin Ω (range x)) = d)
    (φ : MvPolynomial σ Ω →ₐ[Ω] Polynomial L) (a : ∀ P ∈ I, φ P = 0) (b : ∀ P, (φ P).eval 1 = aeval x P) {j : σ} (c : φ (X j) = .X)
    {H} (z : φ H = 0) : H ∈ I := by
  by_contra n
  obtain ⟨s, B⟩ := exists_isTranscendenceBasis Ω (Algebra.adjoin Ω (range x))
  choose p e using fun u : s => (Algebra.adjoin_range_eq_range_aeval Ω x).le u.1.2
  have w674330 := drop ((Polynomial.aeval (1 : L) : Polynomial L →ₐ[L] L).restrictScalars Ω) (a := φ ∘ p) (h := φ (X j - 1)) (by
    convert B.1.map' (f := Subalgebra.val _) Subtype.val_injective using 1
    exact funext fun u => (b _).trans (e u)) (by rw [map_sub, map_one, c]; exact Polynomial.X_sub_C_ne_zero 1) (by simp [c])
  have w399631 := (drop (Ideal.Quotient.liftₐ I φ a) (a := fun o : Option s => mk I (o.elim (X j - 1) p)) (h := mk I H) (by
    convert w674330 using 1
    exact funext fun o => by cases o <;> rfl) (mt Ideal.Quotient.eq_zero_iff_mem.1 n) z).cardinalMk_le_trdeg
  rw [← trdeg_add_eq Ω (Algebra.adjoin Ω (range x)), trdeg_eq_zero (R := Algebra.adjoin Ω (range x)), add_zero] at t'
  rw [Cardinal.mk_option, Cardinal.mk_option, B.cardinalMk_eq_trdeg, t, t'] at w399631
  norm_cast at w399631
  omega
omit [Fintype ι] [Fintype ι'] in
theorem w320133 {y : ι → L} {y' : ι' → L} {f : ι → ι'} (i : f.Injective) (e : ∀ t, y' (f t) = y t) {a : L} {P : MvPolynomial (Option ι) Ω} (p : P ≠ 0)
    (z : aeval (fun o => o.elim a y) P = 0) : ∃ Q : MvPolynomial (Option ι') Ω, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧
      aeval (fun o => o.elim a y') Q = 0 :=
  ⟨rename (Option.map f) P, (map_ne_zero_iff _ (rename_injective _ (Option.map_injective i))).2 p, totalDegree_rename_le _ _,
    (aeval_rename _ _ _).trans ((congrArg (aeval · P) (funext fun o => by cases o <;> simp [e])).trans z)⟩

omit [Fintype ι] [Fintype ι'] in
theorem v132842 {p : MvPolynomial σ Ω} (h : p.totalDegree ≤ d) (l : 1 ≤ d) (x : σ → L) : ∃ P : Polynomial (MvPolynomial σ Ω), P.natDegree ≤ d ∧
    (∀ i, (P.coeff i).totalDegree ≤ d) ∧ P.map (aeval x).toRingHom ≠ 0 ∧ P.eval₂ (aeval x).toRingHom (aeval x p) = 0 := by
  refine ⟨Polynomial.X + Polynomial.C (-p), (Polynomial.natDegree_X_add_C _).trans_le l, fun i => ?_, ((Polynomial.monic_X_add_C _).map _).ne_zero, by
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C, map_neg]; exact add_neg_cancel _⟩
  rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> split_ifs
  exacts [totalDegree_one.trans_le d.zero_le, d.zero_le, (totalDegree_neg p).trans_le h, d.zero_le]
omit [Fintype ι] [Fintype ι'] in
theorem w833574 (o : Option ι) (l : σ) (a w : ℕ) (b : ι → L) (x : σ → L) : ∃ p : MvPolynomial (ι ⊕ σ) Ω, p.totalDegree ≤ a + w ∧
    aeval (Sum.elim b x) p = o.elim 1 b ^ a * x l ^ w :=
  ⟨o.elim 1 (X ∘ .inl) ^ a * X (.inr l) ^ w, (totalDegree_mul _ _).trans (add_le_add ((totalDegree_pow _ _).trans (by cases o <;> simp))
    (totalDegree_X_pow _ _).le), by cases o <;> simp⟩
omit [Fintype ι'] in
theorem w525304 [DecidableEq ι] {B : Matrix ι ι Ω} {p q : Fin m → ι → L} {N N' : Fin m → L} (z : ∀ s, N' s ≠ 0)
    (e : ∀ s u, N' s * p s u = N s * ∑ l, B u l • q s l) (C : Matrix (Fin m → ι) (Fin m → ι) Ω) (η : L) (J : Fin m → ι) :
    (η * ∏ s, N s / N' s) * ((C * w482155 m B).map (algebraMap Ω L) *ᵥ fun T => ∏ s, q s (T s)) J =
      η * (C.map (algebraMap Ω L) *ᵥ fun T => ∏ s, p s (T s)) J := by
  have t : (fun T : Fin m → ι => ∏ s, p s (T s)) = (∏ s, N s / N' s) • ((w482155 m B).map (algebraMap Ω L) *ᵥ fun T => ∏ s, q s (T s)) :=
    funext fun J => by
      rw [Pi.smul_apply, smul_eq_mul, w024362, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ => by rw [div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ (z s)]
  rw [t, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mulVec_mulVec, Matrix.map_mul]
omit [Fintype ι'] in
theorem v482476 [DecidableEq ι] {C : Matrix (Fin 1 → ι) (Fin 1 → ι) Ω} (h : C.det ≠ 0) (p : Fin 1 → ι → L) : ∃ C' : Matrix ι ι Ω, C'.det ≠ 0 ∧
    ∀ u, (C.map (algebraMap Ω L) *ᵥ fun T => ∏ s, p s (T s)) (fun _ => u) = ∑ l, C' u l • p 0 l :=
  ⟨_, (det_submatrix_equiv_self (Equiv.funUnique (Fin 1) ι).symm C).trans_ne h, fun u =>
    ((Equiv.funUnique (Fin 1) ι).symm.sum_comp _).symm.trans (Finset.sum_congr rfl fun l _ => by
      simp only [Fin.prod_univ_one, Algebra.smul_def]; rfl)⟩
section
omit [Fintype ι] [Fintype ι']
variable [CharZero Ω] [CharZero L] {β : ι → Ω} (t : IntermediateField.adjoin ℚ (range β) = ⊤)
include t
theorem w692547 (x : Fin 1 → σ → L) {a : L} (h : a ∈ IntermediateField.adjoin Ω (range x.uncurry)) :
    a ∈ IntermediateField.adjoin ℚ (range (Sum.elim (algebraMap Ω L ∘ β) (x 0))) := by
  let E := IntermediateField.adjoin ℚ (range (Sum.elim (algebraMap Ω L ∘ β) (x 0)))
  have c : ∀ c, algebraMap Ω L c ∈ E.toSubfield := fun c => (t.ge.trans (IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun i =>
    IntermediateField.subset_adjoin ℚ _ ⟨.inl i, rfl⟩)) : ⊤ ≤ E.comap (algebraMap Ω L).toRatAlgHom) trivial
  refine (IntermediateField.adjoin_le_iff (T := E.toSubfield.toIntermediateField c)).2 (range_subset_iff.2 fun ⟨s, l⟩ => ?_) h
  obtain rfl := Subsingleton.elim 0 s
  exact IntermediateField.subset_adjoin ℚ _ ⟨.inr l, rfl⟩
theorem v072991 {b : ι' → Ω} (i : AlgebraicIndependent ℚ b) (a : ∀ l, ∃ P : MvPolynomial (Option ι') ℚ, P ≠ 0 ∧ aeval (fun o => o.elim (β l) b) P = 0)
    {z : Fin 1 × σ → L} (h : IsTranscendenceBasis Ω z) : IsTranscendenceBasis ℚ (Sum.elim (algebraMap Ω L ∘ b) fun s => z (0, s)) := by
  have t0 : IsTranscendenceBasis ℚ b := i.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun w => by
    have m : w ∈ IntermediateField.adjoin ℚ (range β) := t ▸ trivial
    induction m using IntermediateField.adjoin_induction with
    | mem w m =>
      obtain ⟨l, rfl⟩ := m
      obtain ⟨P, p, e⟩ := a l
      exact not_not.1 fun n => p (((i.option_iff_transcendental _).2 n).eq_zero_of_aeval_eq_zero P e)
    | algebraMap w => exact isAlgebraic_algebraMap (algebraMap ℚ (Algebra.adjoin ℚ (range b)) w)
    | add _ _ _ _ p q => exact p.add q
    | inv _ _ p => exact p.inv
    | mul _ _ _ _ p q => exact p.mul q⟩
  convert (isTranscendenceBasis_equiv ((Equiv.sumComm _ _).trans ((Equiv.uniqueProd σ (Fin 1)).symm.sumCongr (.refl ι')))).2
    (t0.sumElim_comp h) using 1
  exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
end

variable (G : ∀ n (H : MvPolynomial σ Ω), H.IsHomogeneous n → (aeval x H = 0 ↔ H ∈ I))
include G
theorem v594492 {f : ι → MvPolynomial σ Ω} {H} (h : ∀ i, (f i).IsHomogeneous d) (h' : H.IsHomogeneous d) (c : ι → Ω) :
    ∑ i, c i • mk I (f i) = mk I H ↔ ∑ i, c i • aeval x (f i) = aeval x H := by
  have : mk I (∑ i, c i • f i) = ∑ i, c i • mk I (f i) := map_sum (mk I) _ _
  rw [← this, Ideal.Quotient.eq, ← G d _ ((v840495 h c).sub h'), map_sub, sub_eq_zero, map_sum]
  simp only [map_smul]
theorem v379739 {f : ι → MvPolynomial σ Ω} (h : ∀ i, (f i).IsHomogeneous d) :
    (LinearIndependent Ω fun i => mk I (f i)) ↔ LinearIndependent Ω fun i => aeval x (f i) := by
  simp only [Fintype.linearIndependent_iff]
  exact forall_congr' fun c => imp_congr_left (by simpa only [map_zero] using v594492 G h (isHomogeneous_zero _ _ _) c)
theorem v405800 {f : ι → MvPolynomial σ Ω} {g : ι' → MvPolynomial σ Ω} (h : ∀ i, (f i).IsHomogeneous d) (h' : ∀ i, (g i).IsHomogeneous d) :
    span Ω (range fun i => mk I (f i)) = span Ω (range fun i => mk I (g i)) ↔
      span Ω (range fun i => aeval x (f i)) = span Ω (range fun i => aeval x (g i)) := by
  simp only [le_antisymm_iff, span_le, range_subset_iff, SetLike.mem_coe, mem_span_range_iff_exists_fun, v594492 G h (h' _), v594492 G h' (h _)]
theorem swap [Fintype σ] {e E : ℕ} {r : Fin 2 → ℕ} {P : ∀ a, Fin (r a) → MvPolynomial σ Ω} (hom : ∀ a j, (P a j).IsHomogeneous (e + 1 + a))
    (ind : ∀ a, LinearIndependent Ω fun j => mk I (P a j))
    (mul : span Ω (range fun j => mk I (P 1 j)) = span Ω (range fun p : σ × Fin (r 0) => mk I (X p.1 * P 0 p.2))) (ne : 0 < r 0)
    {P' : Fin (r 0) → MvPolynomial σ Ω} (hom' : ∀ j, (P' j).IsHomogeneous (E + 1)) {h : L} (h0 : h ≠ 0) {C : Matrix (Fin (r 0)) (Fin (r 0)) Ω}
    (w849597 : C.det ≠ 0) (eq : ∀ j, aeval x (P' j) = h * ∑ l, C j l • aeval x (P 0 l)) : ∃ Q : ∀ a, Fin (r a) → MvPolynomial σ Ω,
      (∀ a j, (Q a j).IsHomogeneous (E + 1 + a)) ∧ (∀ a, LinearIndependent Ω fun j => mk I (Q a j)) ∧
      span Ω (range fun j => mk I (Q 1 j)) = span Ω (range fun p : σ × Fin (r 0) => mk I (X p.1 * Q 0 p.2)) ∧ Q 0 = P' ∧
      (∀ l, ∃ i l', Q 1 l = X i * Q 0 l') ∧ ∃ N ∉ I, ∃ N' ∉ I, N.IsHomogeneous (e + 1) ∧ N'.IsHomogeneous (E + 1) ∧
        ∀ a, ∃ B : Matrix (Fin (r a)) (Fin (r a)) Ω, B.det ≠ 0 ∧ ∀ u, N' * P a u - N * ∑ l, B u l • Q a l ∈ I := by
  have hX : ∀ {n} {H : MvPolynomial σ Ω}, H.IsHomogeneous n → ∀ i, (X i * H).IsHomogeneous (n + 1) := fun p i =>
    add_comm 1 _ ▸ (isHomogeneous_X Ω i).mul p
  have li : ∀ a, LinearIndependent Ω fun j => h * aeval x (P a j) := fun a => ((v379739 G (hom a)).1 (ind a)).map' (LinearMap.mulLeft Ω h)
    (LinearMap.ker_eq_bot.2 (mul_right_injective₀ h0))
  simp only [Finset.mul_sum, mul_smul_comm] at eq
  have s0 : span Ω (range fun j => h * aeval x (P 0 j)) = span Ω (range fun j => aeval x (P' j)) := le_antisymm
    (span_le.2 (range_subset_iff.2 fun u => (mem_span_range_iff_exists_fun Ω).2 ⟨C⁻¹ u, by
      simp only [eq, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← mul_apply, nonsing_inv_mul _ w849597.isUnit, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]⟩))
    (span_le.2 (range_subset_iff.2 fun u => (mem_span_range_iff_exists_fun Ω).2 ⟨C u, (eq u).symm⟩))
  have s1 : span Ω (range fun j => h * aeval x (P 1 j)) = span Ω (range fun p : σ × Fin (r 0) => aeval x (X p.1 * P' p.2)) := by
    have := congrArg (Submodule.map (LinearMap.mulLeft Ω h)) ((v405800 G (hom 1) fun p => hX (hom 0 _) _).1 mul)
    simp only [map_span, ← range_comp', LinearMap.mulLeft_apply, map_mul, aeval_X, mul_left_comm h] at this ⊢
    have a := w764216 (x := x) s0.le
    have b := w764216 (x := x) s0.ge
    exact this.trans (le_antisymm a b)
  obtain ⟨κ, a, w465623, as, al⟩ := exists_linearIndependent' Ω fun p : σ × Fin (r 0) => aeval x (X p.1 * P' p.2)
  have := Fintype.ofInjective a w465623
  have ε : Fin (r 1) ≃ κ := Fintype.equivOfCardEq (by rw [← finrank_span_eq_card al, as, ← s1, finrank_span_eq_card (li 1)])
  let Q : ∀ a, Fin (r a) → MvPolynomial σ Ω := fun | 0 => P' | 1 => fun l => X (a (ε l)).1 * P' (a (ε l)).2
  have hQ : ∀ a j, (Q a j).IsHomogeneous (E + 1 + a) := Fin.forall_fin_two.2 ⟨hom', fun _ => hX (hom' _) _⟩
  have s2 : span Ω (range fun j => aeval x (Q 1 j)) = _ := (congrArg _ (ε.surjective.range_comp _)).trans as
  have s : ∀ a, span Ω (range fun j => h * aeval x (P a j)) = span Ω (range fun j => aeval x (Q a j)) :=
    Fin.forall_fin_two.2 ⟨s0, s1.trans s2.symm⟩
  choose B w187344 eB using fun a => w128421 (li a) (s a).le
  have n := (li 0).ne_zero ⟨0, ne⟩
  have e' : ∀ a u, aeval x (∑ l, B a u l • Q a l) = h * aeval x (P a u) := fun a u => by simp only [map_sum, map_smul, eB]
  refine ⟨Q, hQ, fun a => (v379739 G (hQ a)).2 (linearIndependent_iff_card_eq_finrank_span.2 ?_), (v405800 G (hQ 1) fun p => hX (hQ 0 _) _).2 s2, rfl,
    fun l => ⟨_, _, rfl⟩, P 0 ⟨0, ne⟩, fun z => right_ne_zero_of_mul n ((G _ _ (hom 0 _)).2 z), ∑ l, B 0 ⟨0, ne⟩ l • Q 0 l,
    fun z => n ((e' _ _).symm.trans ((G _ _ (v840495 (hQ 0) _)).2 z)), hom 0 _, v840495 (hQ 0) _, fun a => ⟨B a, w187344 a, fun u =>
      (G _ _ (((v840495 (hQ 0) _).mul (hom a u)).sub (by convert (hom 0 _).mul (v840495 (hQ a) _) using 1; omega))).1 ?_⟩⟩
  · rw [Set.finrank, ← s, finrank_span_eq_card (li a)]
  · rw [map_sub, map_mul, map_mul, e', e']
    ring

end w858682.P.w207268
