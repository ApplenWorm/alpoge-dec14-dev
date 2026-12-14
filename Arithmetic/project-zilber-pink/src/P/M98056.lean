import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.Z.w342249
open MvPolynomial Filter Asymptotics Matrix
theorem w473141 (N : ℕ) : ∀ f : Polynomial ℂ, (fun t : ℝ => f.eval (t : ℂ)) =O[atTop] (fun t => t ^ N) → f.natDegree ≤ N := by
  induction N with
  | zero =>
    exact fun f h => not_lt.1 fun o => not_isBoundedUnder_of_tendsto_atTop (f.tendsto_norm_atTop
      (Polynomial.natDegree_pos_iff_degree_pos.1 o) (z := fun t : ℝ => (t : ℂ)) (by simpa using tendsto_abs_atTop_atTop))
        (IsBigO.isBoundedUnder_le (c := (1 : ℝ)) (by simpa using h))
  | succ N t =>
    intro f h
    have := t f.divX (((h.sub (isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (tendsto_pow_atTop N.succ_ne_zero))) :
      (fun _ => f.coeff 0) =o[atTop] _).isBigO).mul (Complex.isBigO_ofReal_left.2 (isBigO_refl (fun t : ℝ => t⁻¹) _))).congr'
        ((eventually_ne_atTop 0).mono fun x o => by
          conv_lhs => rw [← f.divX_mul_X_add]
          simp [o]) ((eventually_ne_atTop 0).mono fun x o => by simp [pow_succ, o]))
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one] at this; omega
variable {σ κ E : Type} [Fintype σ] [Fintype κ] [Field E] [Algebra E ℂ] {N N' R : ℕ}
theorem w887153 {p : MvPolynomial σ ℂ} {c : ℝ} (h : ∀ v, ‖eval v p‖ ≤ c * (1 + ‖v‖) ^ N) : p.totalDegree ≤ N := Finset.sup_le fun m a => by
  classical
  by_contra l
  refine mem_support_iff.1 a (((coeff_homogeneousComponent m.degree p m).trans (if_pos rfl)).symm.trans ?_)
  rw [MvPolynomial.funext (q := 0) (p := homogeneousComponent m.degree p) fun v => ?_]; rfl
  have := Polynomial.coeff_eq_zero_of_natDegree_lt ((w473141 N (∑ d ∈ p.support, .monomial d.degree (p.coeff d * ∏ i, v i ^ d i))
    (.of_bound (|c| * (1 + ‖v‖) ^ N) ((eventually_ge_atTop 1).mono fun t o => (le_of_eq (congrArg norm ?_)).trans ((h ((t : ℂ) • v)).trans
      ?_)))).trans_lt (not_le.1 l : N < m.degree))
  · simpa [homogeneousComponent_apply, eval_monomial, Finset.sum_filter, Polynomial.coeff_monomial, apply_ite (eval v)] using this
  · simp [eval_eq', Polynomial.eval_finset_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum,
      mul_comm, mul_left_comm, mul_assoc]
  rw [norm_smul, Complex.norm_real, norm_pow, mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self c) (pow_le_pow_left₀ (by positivity) (by linarith [o.trans (le_abs_self t), Real.norm_eq_abs t]) N)
    (by positivity) (abs_nonneg c)
theorem w810398 {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial σ E)} (h : ∀ i j, (M i j).totalDegree ≤ N) :
    M.det.totalDegree ≤ Fintype.card ι * N := det_apply M ▸ totalDegree_finsetSum_le fun _ _ => (totalDegree_smul_le _ _).trans
  ((totalDegree_finset_prod _ _).trans (Finset.sum_le_card_nsmul _ _ N fun _ _ => h _ _))
variable {L : Type} [Field L] [Algebra (MvPolynomial σ E) L] {x x' : L}
variable (σ E) in
def w451435 (N : ℕ) (x : L) : Prop := ∃ c : ℝ, 0 ≤ c ∧ ∀ (v : σ → ℂ) (τ : L →+* ℂ),
  (∀ p : MvPolynomial σ E, τ (algebraMap _ L p) = aeval v p) → ‖τ x‖ ≤ c * (1 + ‖v‖) ^ N
theorem w451435.up (h : w451435 σ E N x) (l : N ≤ N') : w451435 σ E N' x := h.imp fun _ h => ⟨h.1, fun v τ e => (h.2 v τ e).trans
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) l) h.1)⟩
theorem w451435.mul (h : w451435 σ E N x) (h' : w451435 σ E N' x') : w451435 σ E (N + N') (x * x') :=
  let ⟨c, a, p⟩ := h; let ⟨c', b, q⟩ := h'; ⟨c * c', mul_nonneg a b, fun v τ e => by
    rw [map_mul, norm_mul, pow_add, mul_mul_mul_comm]; exact mul_le_mul (p v τ e) (q v τ e) (norm_nonneg _) (by positivity)⟩
theorem w451435.v376620 {ι : Type} {s : Finset ι} {f : ι → L} (h : ∀ i, w451435 σ E N (f i)) (k : ℕ) (c : ℝ) (l : ∀ (τ : L →+* ℂ),
    (∀ a : E, τ (algebraMap (MvPolynomial σ E) L (C a)) = algebraMap E ℂ a) → ‖τ x‖ ≤ |c| * (∑ i ∈ s, ‖τ (f i)‖) ^ k) : w451435 σ E (N * k) x := by
  choose b p q using h
  exact ⟨|c| * (∑ i ∈ s, b i) ^ k, mul_nonneg (abs_nonneg c) (pow_nonneg (Finset.sum_nonneg fun i _ => p i) k), fun v τ e =>
    (l τ fun a => (e _).trans (aeval_C v a)).trans (by
      rw [mul_assoc, pow_mul, ← mul_pow, Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Finset.sum_le_sum fun i _ => q i v τ e) k) (abs_nonneg c))⟩
theorem w972652 {p : MvPolynomial σ E} (h : p.totalDegree ≤ N) : w451435 σ E N (algebraMap _ L p) :=
  ⟨∑ d ∈ p.support, ‖algebraMap E ℂ (p.coeff d)‖, by positivity, fun v τ e => by
    rw [e, aeval_def, eval₂_eq', Finset.sum_mul]
    refine norm_sum_le_of_le _ fun d m => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_pi_norm v i).trans (le_add_of_nonneg_left one_pos.le)) _)).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (by simp) ((Finsupp.degree_eq_sum d).ge.trans ((le_totalDegree m).trans h))⟩
theorem v485831 {Q : Polynomial (MvPolynomial σ E)} (h : ∀ i, (Q.coeff i).totalDegree ≤ N) (e : Polynomial.aeval x Q = 0) :
    w451435 σ E N (algebraMap _ L Q.leadingCoeff * x) := by
  refine (w451435.v376620 (s := .range (Q.natDegree + 1)) (fun i => w972652 (h i)) 1 1 fun τ _ => ?_).up (mul_one N).le
  rw [abs_one, one_mul, pow_one, map_mul, norm_mul, Finset.sum_range_succ]
  obtain l | l := le_total ‖τ x‖ 1
  · exact (mul_le_of_le_one_right (norm_nonneg _) l).trans (le_add_of_nonneg_left (by positivity))
  replace e := congrArg τ e
  rw [Polynomial.aeval_eq_sum_range, map_sum, map_zero, Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at e
  simp only [Algebra.smul_def, map_mul, map_pow] at e
  refine le_trans (le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le l) Q.natDegree)) (le_add_of_nonneg_right (norm_nonneg _))
  rw [mul_right_comm, ← norm_pow, ← norm_mul, Polynomial.leadingCoeff, ← e, norm_neg, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans (Finset.sum_mul _ _ ‖τ x‖ ▸ Finset.sum_le_sum fun i m => ?_)
  rw [norm_mul, mul_assoc, norm_pow, norm_pow, ← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l (Finset.mem_range.1 m)) (norm_nonneg _)
theorem box {K : Type} [Field K] [Algebra K L] {u : κ → L} (h : ∀ j, IsIntegral K (u j) ∧ (minpoly K (u j)).natDegree ≤ R) (s : Finset κ) :
    ∃ T : Finset L, T.card ≤ R ^ s.card ∧ (∀ t ∈ T, ∃ l : List κ, l.length ≤ R * s.card ∧ (l.map u).prod = t) ∧
      (Algebra.adjoin K (u '' s)).toSubmodule = Submodule.span K T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨{1}, by simp, by simp, by simp [Algebra.toSubmodule_bot, Submodule.one_eq_span]⟩
  | insert j s n t =>
    obtain ⟨T, a, b, c⟩ := t
    rw [Finset.card_insert_of_notMem n, Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, Algebra.adjoin_union_coe_submodule, c,
      ← Submodule.span_range_natDegree_eq_adjoin (minpoly.monic (h j).1) (minpoly.aeval K _), Submodule.span_mul_span, ← Finset.coe_mul]
    refine ⟨_, Finset.card_mul_le.trans (pow_succ' R _ ▸ Nat.mul_le_mul (Finset.card_image_le.trans (by simpa using (h j).2)) a), fun t m => ?_, rfl⟩
    obtain ⟨_, p, t, q, rfl⟩ := Finset.mem_mul.1 m
    obtain ⟨⟨i, p', rfl⟩, l, u, rfl⟩ := And.intro (Finset.mem_image.1 p) (b t q)
    exact ⟨.replicate i j ++ l, by have := (h j).2; simp [mul_add] at p' ⊢; omega, by simp⟩
variable (w807418 : DenseRange (algebraMap E ℂ)) {t : σ → ℂ} (ht : AlgebraicIndependent E t) (K : Type) [Field K] [Algebra (MvPolynomial σ E) K]
  [IsFractionRing (MvPolynomial σ E) K] [Algebra K L] [IsScalarTower (MvPolynomial σ E) K L] [CharZero K]
include w807418 ht
theorem v159054 [FiniteDimensional K L] (h : w451435 σ E N x) : ∃ p : MvPolynomial σ E, p.totalDegree ≤ N ∧ algebraMap _ K p = Algebra.trace K L x := by
  obtain ⟨c, -, h⟩ := h
  have k : ∀ p q : MvPolynomial σ E, algebraMap _ K p = Algebra.trace K L x * algebraMap _ K q → ∀ v : σ → ℂ,
      ‖aeval v p‖ ≤ Module.finrank K L * c * (1 + ‖v‖) ^ N * ‖aeval v q‖ := fun p q e v => by
    have w130284 : ∀ p : MvPolynomial σ E, Continuous fun v : σ → ℂ => aeval (v + t) p := fun p => by
      simp only [aeval_def, eval₂_eq']; fun_prop
    rw [← sub_add_cancel v t]
    refine (DenseRange.piMap fun _ => w807418).induction_on (v - t) (isClosed_le (w130284 p).norm (.mul (by fun_prop) (w130284 q).norm)) fun a => ?_
    have i : AlgebraicIndependent E (Pi.map (fun _ => algebraMap E ℂ) a + t) := by
      simpa [Pi.add_def, add_comm] using ht.polynomial_aeval_of_transcendental (f := fun i => .X + .C (a i)) fun i =>
        Polynomial.transcendental _ (by simp) (by simp)
    generalize Pi.map (fun _ => algebraMap E ℂ) a + t = w at i ⊢
    replace i : Function.Injective (aeval w : MvPolynomial σ E →ₐ[E] ℂ).toRingHom := i
    let := (IsFractionRing.lift (K := K) i).toAlgebra
    have l : ∀ p : MvPolynomial σ E, algebraMap K ℂ (algebraMap _ K p) = aeval w p := IsFractionRing.lift_algebraMap i
    rw [← l, e, map_mul, l, norm_mul, trace_eq_sum_embeddings, mul_assoc (_ : ℝ) c, ← AlgHom.card K L ℂ, ← nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun τ _ => h _ τ.toRingHom fun p => by
      rw [IsScalarTower.algebraMap_apply _ K L]; exact (τ.commutes _).trans (l p))) (norm_nonneg _)
  obtain ⟨p, q, a, b⟩ := IsFractionRing.exists_reduced_fraction (MvPolynomial σ E) (Algebra.trace K L x)
  obtain ⟨n, d⟩ := (vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (Ideal.span {q.1})).le (fun v m => norm_le_zero_iff.1 (by
    simpa [m q.1 (Ideal.subset_span rfl)] using k p q (b ▸ (IsLocalization.mk'_spec K p q).symm) v) : p ∈ _)
  obtain ⟨r, e⟩ := (a.pow_left.symm.isUnit_of_dvd (Ideal.mem_span_singleton.1 d)).dvd (a := p)
  replace e : algebraMap _ K r = Algebra.trace K L x := b ▸ IsLocalization.eq_mk'_iff_mul_eq.2 (by rw [← map_mul, e, mul_comm])
  refine ⟨r, le_trans (le_of_eq ?_) (w887153 (p := map (algebraMap E ℂ) r) fun v => by simpa [aeval_def] using k r 1 (by simp [e]) v), e⟩
  rw [totalDegree, totalDegree, support_map_of_injective _ (algebraMap E ℂ).injective]
end w399838.Z.w342249
