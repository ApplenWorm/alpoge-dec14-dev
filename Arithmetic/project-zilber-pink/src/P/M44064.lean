import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w975152.K
open Matrix Polynomial Module
open NormedSpace (exp)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A B N P P' : Matrix ι ι ℂ}

def v132842 (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := (2 : ℂ)⁻¹ • (A ^ 2 + A)
theorem w174254 (k : ℕ) [k.AtLeastTwo] (h : (ofNat(k) : ℕ) • A = 0) : A = 0 :=
  Matrix.ext fun i j => (smul_eq_zero.1 (show k • A i j = 0 from congrFun₂ h i j)).resolve_left (NeZero.ne _)
theorem w142295 (A : Matrix ι ι ℂ) : v132842 A - v132842 (-A) = A := by
  rw [v132842, v132842, ← smul_sub, neg_sq, add_sub_add_left_eq_sub, sub_neg_eq_add, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]
theorem w757415 {G : Matrix ι κ ℂ} {B : Matrix κ κ ℂ} (h : A * G = G * B) : v132842 A * G = G * v132842 B := by
  rw [v132842, v132842, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, sq, sq, Matrix.mul_assoc, h, ← Matrix.mul_assoc, h,
    Matrix.mul_assoc]
section
variable (h : A ^ 3 = A)
include h
theorem w571971 : (-A) ^ 3 = -A := by rw [Odd.neg_pow (by decide), h]
theorem w335788 : v132842 A * A = v132842 A := by rw [v132842, smul_mul_assoc, add_mul, ← pow_succ, h, add_comm, sq]
theorem w435615 : A * v132842 A = v132842 A := (w757415 rfl).symm.trans (w335788 h)
theorem w078241 : v132842 A * v132842 A = v132842 A := by
  rw [w757415 ((w435615 h).trans (mul_one _).symm), v132842.eq_1 1, one_pow, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, mul_one]
theorem w778835 (e : A * N = N * (A + 1)) : N ^ 3 = 0 ∧ N * v132842 A = 0 ∧ v132842 (-A) * N = 0 := by
  have h1 : N ^ 3 * (A + 3) = A * N ^ 3 := by linear_combination (norm := noncomm_ring) -(e * N ^ 2 + N * e * N + N ^ 2 * e)
  have h2 : N ^ 3 * (A + 3) ^ 3 = A ^ 3 * N ^ 3 := SemiconjBy.pow_right h1 3
  have h3 : N * (A + 1) ^ 3 = A ^ 3 * N := SemiconjBy.pow_right e.symm 3
  have h4 : N * (A ^ 2 + A) = 0 := w174254 3 (by linear_combination (norm := noncomm_ring) h3 + e + h * N - N * h)
  refine ⟨w174254 120 ?_, by rw [v132842, mul_smul_comm, h4, smul_zero], ?_⟩
  · generalize N ^ 3 = M at h1 h2
    linear_combination (norm := noncomm_ring) (h2 - h1 + h * M) * (6 * A ^ 2 - 9 * A + 5) - M * h * (6 * A ^ 2 + 45 * A + 86)
  rw [v132842, smul_mul_assoc, show ((-A) ^ 2 + -A) * N = 0 by linear_combination (norm := noncomm_ring) h4 + A * e + e * A, smul_zero]
end
theorem w667834 (h : A * A = A) : A.trace = A.rank := by
  have := (LinearMap.IsIdempotentElem.isProj_range (toLin' A) (by rw [IsIdempotentElem, End.mul_eq_comp, ← toLin'_mul, h])).trace
  rwa [trace_toLin'_eq] at this
theorem v857391 (h : B.rank ≤ (A * B).rank) : ∃ S, B = S * (A * B) := by
  rw [← rank_transpose, ← rank_transpose (A * B), transpose_mul, rank, rank, mulVecLin_mul] at h
  choose S hS using fun i => (Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _) h).ge ⟨Pi.single i 1, rfl⟩
  exact ⟨of S, Matrix.ext fun i j => (congrFun (show S i ᵥ* (A * B) = B.row i by simpa using hS i) j).symm⟩

theorem v930599 {s : Finset ℂ} (h : aeval A (∏ c ∈ s, (X - C c)) = 0) :
    ∃ (P P' : Matrix ι ι ℂ) (a : ι → ℂ), P' * P = 1 ∧ A = P * diagonal a * P' ∧ ∀ i, a i ∈ s := by
  have h' : aeval (toLinAlgEquiv' A) (∏ c ∈ s, (X - C c)) = 0 := by rw [aeval_algHom_apply, h, map_zero]
  have t := (End.isSemisimple_of_squarefree_aeval_eq_zero (separable_prod_X_sub_C_iff'.2 fun _ _ _ _ => id).squarefree
    h').iSup_eigenspace_eq_top
  obtain ⟨b, w747348, w583709, w462446⟩ := exists_linearIndependent ℂ (⋃ c, (End.eigenspace (toLinAlgEquiv' A) c : Set (ι → ℂ)))
  rw [← Submodule.iSup_eq_span, t] at w583709
  let β₀ := Basis.mk w462446 (by rw [Subtype.range_coe, w583709])
  let β := β₀.reindex (β₀.indexEquiv (Pi.basisFun ℂ ι))
  choose a ha using fun i => Set.mem_iUnion.1 (w747348 (show β i ∈ b by simp [β, β₀]))
  have u := (Pi.basisFun ℂ ι).toMatrix_mul_toMatrix_flip β
  refine ⟨_, _, a, mul_eq_one_comm.1 u, ?_, fun i => ?_⟩
  · rw [← mul_one A, ← u, ← mul_assoc]
    congr 1
    ext j i
    rw [mul_diagonal, mul_comm]
    exact congrFun ((toLinAlgEquiv'_apply A _).symm.trans (End.mem_eigenspace_iff.1 (ha i))) j
  have := End.aeval_apply_of_hasEigenvector (p := ∏ c ∈ s, (X - C c)) ⟨ha i, β.ne_zero i⟩
  simpa [h', β.ne_zero, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using this.symm
theorem w031293 {q : ℂ[X]} (s : q.Separable) (h : aeval A q = 0) :
    ∃ (P P' : Matrix ι ι ℂ) (a : ι → ℂ), P' * P = 1 ∧ A = P * diagonal a * P' ∧ ∀ i, a i ∈ q.roots := by
  rw [(IsAlgClosed.splits q).eq_prod_roots, map_mul, aeval_C, ← Algebra.smul_def,
    smul_eq_zero_iff_right (leadingCoeff_ne_zero.2 s.ne_zero)] at h
  exact v930599 (s := ⟨q.roots, nodup_roots s⟩) h
def v201174 (u : P' * P = 1) : (ι → ℂ) →ₐ[ℂ] Matrix ι ι ℂ := .ofLinearMap
  ⟨⟨fun a => P * diagonal a * P', fun a b => by rw [← add_mul, ← mul_add, diagonal_add]; rfl⟩, fun c a => by
    simp only [diagonal_smul, mul_smul_comm, smul_mul_assoc]; rfl⟩ (by
      simpa [show diagonal (1 : ι → ℂ) = 1 from diagonal_one] using mul_eq_one_comm.1 u) fun a b => by
    change P * _ * P' = P * _ * P' * (P * _ * P')
    rw [mul_assoc _ P', ← mul_assoc P', ← mul_assoc P', u, one_mul, ← mul_assoc, mul_assoc P (diagonal a),
      diagonal_mul_diagonal]; rfl
section
variable (u : P' * P = 1) (a : ι → ℂ)
include u
theorem w524589 (j : ℕ) : (P * diagonal a * P') ^ j = P * diagonal (a ^ j) * P' := (map_pow (v201174 u) a j).symm
theorem w788543 : (P * diagonal a * P').trace = ∑ i, a i := by rw [trace_mul_cycle, u, one_mul, trace_diagonal]
theorem w192080 (q : ℂ[X]) : aeval (P * diagonal a * P') q = P * diagonal (fun i => q.eval (a i)) * P' :=
  (aeval_algHom_apply (v201174 u) a q).trans (congrArg (v201174 u) (funext fun i => (aeval_algHom_apply (Pi.evalAlgHom ℂ _ i) a q).symm))
theorem w506992 : spectrum ℂ (P * diagonal a * P') = Set.range a :=
  (spectrum.units_conjugate (u := ⟨P, P', mul_eq_one_comm.1 u, u⟩)).trans (spectrum_diagonal a)
theorem w819982 : exp (P * diagonal a * P') = P * diagonal (fun i => Complex.exp (a i)) * P' := by
  rw [Complex.exp_eq_exp_ℂ, ← Pi.exp_def, ← exp_diagonal]
  exact Matrix.exp_units_conj ⟨P, P', mul_eq_one_comm.1 u, u⟩ _
end
theorem w597172 {α : Type} (s : Finset α) (b : α → ℂ) (ψ : ℂ → ℂ) : ∃ q : ℂ[X], ∀ i ∈ s, q.eval (b i) = ψ (b i) := by
  classical
  exact ⟨_, fun i m => Lagrange.eval_interpolate_at_node (s := s.image b) (v := id) ψ (Set.injOn_id _) (Finset.mem_image_of_mem b m)⟩
theorem w218967 {α : Type} {s : Finset α} {c b : α → ℂ} (h : ∀ j, ∑ i ∈ s, c i * b i ^ j = 0) (ψ : ℂ → ℂ) :
    ∑ i ∈ s, c i * ψ (b i) = 0 := by
  obtain ⟨q, e⟩ := w597172 s b ψ
  rw [← Finset.sum_congr rfl fun i m => congrArg _ (e i m)]
  simp only [eval_eq_sum_range, Finset.mul_sum, mul_left_comm (c _)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, h, mul_zero, Finset.sum_const_zero]
theorem v844016 {a b : ι → ℂ} (h : ∀ j, ∑ i, a i ^ j = ∑ i, b i ^ j) :
    (∀ ψ : ℂ → ℂ, ∑ i, ψ (a i) = ∑ i, ψ (b i)) ∧ ∀ i, ∃ j, b j = a i := by
  classical
  have k : ∀ ψ : ℂ → ℂ, ∑ i, ψ (a i) = ∑ i, ψ (b i) := fun ψ => by
    simpa [add_neg_eq_zero] using w218967 (s := .univ) (c := Sum.elim 1 (-1)) (b := Sum.elim a b) (fun j => by simp [h]) ψ
  refine ⟨k, fun i => by_contra fun z => ?_⟩
  have := k fun x => if x = a i then 1 else 0
  simp only [Finset.sum_boole, not_exists.1 z, Finset.filter_false, Nat.cast_inj, Finset.card_empty, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at this
  exact this (Finset.mem_univ i) rfl
theorem v954721 {Q : MvPolynomial (ι × ι) ℂ} {b x : ι → ℂ} (r : ∀ m m' : ι → ℕ, ∏ i, b i ^ m i = ∏ i, b i ^ m' i →
    ∏ i, x i ^ m i = ∏ i, x i ^ m' i) (h : ∀ j : ℕ, Q.eval (fun i => (P * diagonal (b ^ j) * P') i.1 i.2) = 0) :
    Q.eval (fun i => (P * diagonal x * P') i.1 i.2) = 0 := by
  obtain ⟨F, e⟩ : ∃ F : MvPolynomial ι ℂ, ∀ t, Q.eval (fun i => (P * diagonal t * P') i.1 i.2) = F.eval t :=
    ⟨Q.aeval fun i => ∑ l, .C (P i.1 l) * .X l * .C (P' l i.2), fun t => .symm
      ((MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval t) Q).trans (congrArg (Q.eval ·) (funext fun i => by
        rw [mul_apply]; simp)))⟩
  simp only [e, MvPolynomial.eval_eq', Pi.pow_apply] at h ⊢
  replace h : ∀ j, ∑ m ∈ F.support, F.coeff m * (∏ i, b i ^ m i) ^ j = 0 := fun j => by
    simpa only [← Finset.prod_pow, pow_right_comm _ j] using h j
  simpa only [Function.FactorsThrough.extend_apply r] using
    w218967 h (Function.extend (fun m : ι → ℕ => ∏ i, b i ^ m i) (fun m => ∏ i, x i ^ m i) 0)
theorem w553964 (a : ι → ℂˣ) (h : ∀ z ∈ Subgroup.closure (Set.range a), IsOfFinOrder z → z = 1) :
    ∃ u : ι → ℂ, (∀ i, Complex.exp (u i) = a i) ∧ ∀ i j l, a i * a j = a l → u i + u j = u l := by
  let Γ := Subgroup.closure (Set.range a)
  have : Group.FG Γ := Group.closure_finite_fg _
  have : Module.Finite ℤ (Additive Γ) := Module.Finite.iff_addGroup_fg.2 inferInstance
  have : IsMulTorsionFree Γ := .of_not_isOfFinOrder fun z n f => n (Subtype.ext (h _ z.2 (Γ.subtype.isOfFinOrder f)))
  obtain ⟨φ, e⟩ := Module.projective_lifting_property (R := ℤ) (AddMonoidHom.mk' (fun z : ℂ => Additive.ofMul
    (Units.mk0 _ z.exp_ne_zero)) fun x y => Units.ext (Complex.exp_add x y)).toIntLinearMap Γ.subtype.toAdditive.toIntLinearMap
    fun z => ⟨Complex.log z.toMul.1, Units.ext (Complex.exp_log z.toMul.ne_zero)⟩
  exact ⟨fun i => φ (.ofMul ⟨a i, Subgroup.subset_closure ⟨i, rfl⟩⟩), fun i => congrArg Units.val (LinearMap.congr_fun e _),
    fun i j l k => (φ.map_add _ _).symm.trans (congrArg φ (Subtype.ext k))⟩
theorem w891384 (h : IsNilpotent A) : IsNilpotent.exp A = exp A := by
  obtain ⟨k, e⟩ := h
  rw [IsNilpotent.exp_eq_sum e, NormedSpace.exp_eq_tsum ℚ]
  exact (tsum_eq_sum fun i m => by rw [pow_eq_zero_of_le (not_lt.1 (mt Finset.mem_range.2 m)) e, smul_zero]).symm
theorem small (A B : Matrix ι ι ℂ) : ∃ (k : ℕ) (t : ℂ), (k + 1 : ℕ) • t = 1 ∧ IsUnit (B * exp (t • A) + (1 - B)) := by
  open scoped Matrix.Norms.Operator in
  have c : Continuous fun t : ℂ => (B * exp (t • A) + (1 - B)).det := by fun_prop
  obtain ⟨k, h⟩ := (((c.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).eventually_ne (b₂ := 0) (by simp)).exists
  exact ⟨k, _, by rw [nsmul_eq_mul, Nat.cast_succ, mul_one_div_cancel (Nat.cast_add_one_ne_zero k)],
    (isUnit_iff_isUnit_det _).2 h.isUnit⟩
theorem w119670 {G : Matrix ι κ ℂ} {B : Matrix κ κ ℂ} (h : A * G = G * B) (i : ℕ) : A ^ i * G = G * B ^ i := by
  induction i with
  | zero => simp
  | succ i e => rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem w163230 {G : Matrix ι κ ℂ} {B : Matrix κ κ ℂ} (h : A * G = G * B) (q : ℂ[X]) : aeval A q * G = G * aeval B q := by
  simp only [aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, w119670 h]
theorem w993479 {G : Matrix ι κ ℂ} {B : Matrix κ κ ℂ} (h : A * G = G * B) : exp A * G = G * exp B := by
  open scoped Matrix.Norms.Operator in
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map (AddMonoidHom.mk' (· * G) fun a b => Matrix.add_mul a b G)
    (by change Continuous (· * G); fun_prop)).unique (HasSum.congr_fun ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B).map
      (AddMonoidHom.mk' (G * ·) (Matrix.mul_add G)) (by change Continuous (G * ·); fun_prop)) fun i => by simp [w119670 h])
theorem w390441 (h : ∀ j, (A ^ j).trace = (B ^ j).trace) (t : ℂ) : (exp (t • A)).trace = (exp (t • B)).trace := by
  open scoped Matrix.Norms.Operator in
  have k := fun A : Matrix ι ι ℂ => (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • A)).map (traceAddMonoidHom ι ℂ)
    (continuous_id.matrix_trace)
  exact (k A).unique (HasSum.congr_fun (k B) fun i => by simp [_root_.smul_pow, h])
theorem w604291 {G : Matrix κ ι ℂ} (h : ∀ t : ℂ, G * exp (t • A) * B = 0) : G * A * B = 0 := by
  ext i j
  let f : Matrix ι ι ℂ →ₗ[ℂ] ℂ := ⟨⟨fun X => (G * X * B) i j, fun a b => by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
  open scoped Matrix.Norms.Operator in
  have := f.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hasDerivAt_exp_smul_const A (0 : ℂ))
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
  exact this.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq (.of_forall fun t => congrFun₂ (h t) i j))
theorem v236714 (h : A * A = A) : ∃ (G : Matrix (Fin A.rank) ι ℂ) (S : Matrix ι (Fin A.rank) ℂ), G * S = 1 ∧ S * G = A := by
  have e : LinearMap.range (toLin' A) ≃ₗ[ℂ] Fin A.rank → ℂ := ((finBasis ℂ (LinearMap.range (toLin' A))).equivFun :)
  refine ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ (toLin' A).rangeRestrict), LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ e.symm.toLinearMap), ?_, ?_⟩ <;>
    refine toLin'.injective (LinearMap.ext fun v => ?_) <;> rw [toLin'_mul, toLin'_toMatrix', toLin'_toMatrix']
  · obtain ⟨⟨_, w, rfl⟩, rfl⟩ := e.surjective v
    simpa [Subtype.ext_iff] using congrArg (· *ᵥ w) h
  simp
theorem v072991 (V : Submodule ℂ (ι → ℂ)) : ∃ (d : ℕ) (B : Matrix (Fin d) ι ℂ) (B' : Matrix ι (Fin d) ℂ), B * B' = 1 ∧
    (∀ w, w ᵥ* B ∈ V) ∧ ∀ v ∈ V, v ᵥ* (B' * B) = v := by
  obtain ⟨f, h⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  have k : ∀ v ∈ V, LinearMap.toMatrix' (V.subtype ∘ₗ f) *ᵥ v = v := fun v m =>
    (LinearMap.toMatrix'_mulVec _ v).trans (congrArg Subtype.val (LinearMap.congr_fun h ⟨v, m⟩))
  have l : ∀ v, LinearMap.toMatrix' (V.subtype ∘ₗ f) *ᵥ v ∈ V := fun v => LinearMap.toMatrix'_mulVec _ v ▸ (f v).2
  obtain ⟨G, S, a, b⟩ := v236714 (ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans (k _ (l v)))
  exact ⟨_, Sᵀ, Gᵀ, by rw [← transpose_mul, a, transpose_one], fun w => by
    rw [vecMul_transpose, ← Matrix.mul_one S, ← a, ← Matrix.mul_assoc, b, ← mulVec_mulVec]; exact l _,
    fun v m => by rw [← transpose_mul, vecMul_transpose, b, k v m]⟩
theorem w444205 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (δ : Derivation R S S) {Y Z : Matrix ι ι S}
    (h : Y.map δ = Z * Y - Y * Z) (j : ℕ) : δ (Y ^ j).trace = 0 := by
  have : (Y ^ j).map δ = Z * Y ^ j - Y ^ j * Z := by
    induction j with
    | zero => ext a b; simp [one_apply, apply_ite δ]
    | succ j e =>
      rw [pow_succ, show (Y ^ j * Y).map δ = Y ^ j * Y.map δ + (Y ^ j).map δ * Y from Matrix.ext fun a b => by
        simp [mul_apply, Finset.sum_add_distrib, mul_comm, add_comm], e, h]
      noncomm_ring
  rw [show δ (Y ^ j).trace = ((Y ^ j).map δ).trace from map_sum δ _ _, this, trace_sub, trace_mul_comm, sub_self]
theorem v989340 (F : Type) [Field F] [Algebra F ℂ] {σ : Type} (f : MvPolynomial σ ℂ) : ∃ (τ : Type) (β : τ → ℂ) (s : Finset τ)
    (Q : τ → MvPolynomial σ F), LinearIndependent F β ∧ f = ∑ b ∈ s, β b • (Q b).map (algebraMap F ℂ) := by
  classical
  let β := Basis.ofVectorSpace F ℂ
  refine ⟨_, β, f.support.biUnion fun m => (β.repr (f.coeff m)).support, fun b => ∑ m ∈ f.support, .monomial m
    (β.repr (f.coeff m) b), β.linearIndependent, f.as_sum.trans (.trans (Finset.sum_congr rfl fun m k => ?_)
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => by rw [map_sum, Finset.smul_sum])))⟩
  simp only [MvPolynomial.map_monomial, MvPolynomial.smul_monomial, ← map_sum, smul_eq_mul, mul_comm (β _), ← Algebra.smul_def]
  exact congrArg _ ((β.linearCombination_repr _).symm.trans (Finsupp.sum_of_support_subset _
    (Finset.subset_biUnion_of_mem (fun m => (β.repr (f.coeff m)).support) k) _ fun _ _ => zero_smul _ _))
theorem w894521 (h : A ^ 3 = A) : ∃ (P P' : Matrix ι ι ℂ) (c : ι → ℤ), P' * P = 1 ∧ A = P * diagonal (fun i => (c i : ℂ)) * P' ∧
    ∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1 := by
  classical
  obtain ⟨P, P', a, u, e, m⟩ := v930599 (A := A) (s := ({0, 1, -1} : Finset ℤ).image Int.cast) (by
    rw [Finset.prod_image Int.cast_injective.injOn]
    simp
    linear_combination (norm := noncomm_ring) h)
  choose c c1 c2 using fun i => Finset.mem_image.1 (m i)
  exact ⟨P, P', c, u, funext c2 ▸ e, by simpa using c1⟩
theorem spec {c : ℂ} : c ∈ spectrum ℂ A ↔ ∃ w ≠ 0, w ᵥ* A = c • w := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_vecMul_eq_zero_iff]
  simp only [Algebra.algebraMap_eq_smul_one, vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero, eq_comm]
theorem w734445 (u : P' * P = 1) (b : ι → ℂ) : aeval (P * diagonal b * P') (∏ c ∈ Finset.univ.image b, (X - C c)) = 0 :=
  (w192080 u b _).trans ((congrArg (v201174 u) (funext fun i => (eval_prod _ _ _).trans (Finset.prod_eq_zero
    (Finset.mem_image_of_mem b (Finset.mem_univ i)) (by simp)))).trans (map_zero _))
theorem v485831 (u : P' * P = 1) {b : ι → ℂ} {N : ℕ} (p : 0 < N) (z : ∀ i, b i ≠ 0) (h : A ^ N = P * diagonal b * P') :
    ∃ (P P' : Matrix ι ι ℂ) (a : ι → ℂ), P' * P = 1 ∧ A = P * diagonal a * P' ∧ ∀ i, ∃ j, b j = a i ^ N := by
  obtain ⟨S, S', a, v, e, -⟩ := w031293 (A := A) (q := expand ℂ N (∏ c ∈ Finset.univ.image b, (X - C c))) (by
    rw [map_prod]
    exact separable_prod' (fun x _ y _ d => (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 d).isUnit).map (expand ℂ N).toRingHom)
      (Finset.forall_mem_image.2 fun i _ => by simpa using separable_X_pow_sub_C _ (Nat.cast_ne_zero.2 p.ne') (z i)))
    (by rw [expand_aeval, h, w734445 u])
  exact ⟨S, S', a, v, e, fun i => (w506992 u b).le (by rw [← h, e, w524589 v, w506992 v]; exact ⟨i, rfl⟩)⟩
theorem w961977 {g : ι → ℂ} (z : ∀ i, g i ≠ 0) (m m' : ι → ℕ) :
    ∏ i, g i ^ ((m i : ℤ) - m' i) = 1 ↔ ∏ i, g i ^ m i = ∏ i, g i ^ m' i := by
  simp only [zpow_sub₀ (z _), zpow_natCast, Finset.prod_div_distrib]
  exact div_eq_one_iff_eq (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (z i))
theorem w732581 {s : Set ℂ} (h : ∀ z ∈ Subgroup.closure {z : ℂˣ | z.1 ∈ s}, IsOfFinOrder z → z = 1) {g : ι → ℂ} (z : ∀ i, g i ≠ 0)
    (a : ∀ i, g i ∈ s) (m : ι → ℤ) (f : IsOfFinOrder (∏ i, g i ^ m i)) : ∏ i, g i ^ m i = 1 := by
  have e : (∏ i, Units.mk0 _ (z i) ^ m i).1 = ∏ i, g i ^ m i := by simp
  rw [← e] at f ⊢
  exact congrArg _ (h _ (prod_mem fun i _ => zpow_mem (Subgroup.subset_closure (by exact a i)) _) (Units.isOfFinOrder_val.1 f))
theorem w980223 : Function.Injective fun i : ℤ => Complex.exp i := fun a b h => by
  simpa [Complex.norm_exp] using congrArg norm h
theorem v454453 {x : ι → ℂ} (J : κ → ι) : ∏ s, x (J s) = ∏ i, x i ^ (Finset.univ.filter (J · = i)).card := by
  rw [← Finset.prod_fiberwise' Finset.univ J]; simp
theorem v740357 (p : ℕ) [f : Fact p.Prime] : (2 * p : ℤ_[p]) ∣ p ^ 2 := by
  refine sq (p : ℤ_[p]) ▸ mul_dvd_mul_right ((eq_or_ne p 2).elim (fun h => ⟨1, by simp [h]⟩) fun h => IsUnit.dvd ?_) _
  exact PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes f.1 Nat.prime_two).2 h))
theorem w634777 {N : ℕ} {v : ι → ℂ} (h : A ^ N *ᵥ v = 0) : exp A *ᵥ v = ∑ i ∈ Finset.range N, (i.factorial : ℂ)⁻¹ • A ^ i *ᵥ v := by
  open scoped Matrix.Norms.Operator in
  refine ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map (AddMonoidHom.mk' (· *ᵥ v) fun a b => add_mulVec a b v)
    (by change Continuous (· *ᵥ v); fun_prop)).unique (HasSum.congr_fun (hasSum_sum_of_ne_finset_zero fun i m => ?_)
      fun i => smul_mulVec _ _ _)
  rw [← Nat.sub_add_cancel (not_lt.1 (mt Finset.mem_range.2 m)), pow_add, ← mulVec_mulVec, h, mulVec_zero, smul_zero]
theorem w415079 : Squarefree (X ^ 3 - X : ℂ[X]) := Separable.squarefree ⟨C 2⁻¹ * (-9 * X), C 2⁻¹ * (3 * X ^ 2 - 2), by
  rw [mul_assoc, mul_assoc (C _), ← mul_add, ← C_1, ← inv_mul_cancel₀ (two_ne_zero' ℂ), C_mul]
  simp [map_ofNat]
  ring⟩

end w581521.w975152.K
