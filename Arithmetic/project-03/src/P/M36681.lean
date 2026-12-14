module
public import P.M83133

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem w354460 {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    {x : ℝ} (hx : ∀ i j, ‖A i j‖ ≤ x) :
    ‖A.det‖ ≤ (Fintype.card ι).factorial * x ^ Fintype.card ι := by
  have h0 : ∀ σ : Equiv.Perm ι,
      ‖(Equiv.Perm.sign σ • ∏ i, A (σ i) i : ℂ)‖ ≤ x ^ Fintype.card ι := by
    intro σ
    have hs : ‖(Equiv.Perm.sign σ • ∏ i, A (σ i) i : ℂ)‖ = ∏ i, ‖A (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, Units.smul_def, norm_prod]
    rw [hs, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hx _ _)
  calc ‖A.det‖ = ‖∑ σ : Equiv.Perm ι, Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ := by
        rw [Matrix.det_apply]
    _ ≤ ∑ σ : Equiv.Perm ι, ‖(Equiv.Perm.sign σ • ∏ i, A (σ i) i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, x ^ Fintype.card ι := Finset.sum_le_sum fun σ _ => h0 σ
    _ = (Fintype.card ι).factorial * x ^ Fintype.card ι := by
        simp [Fintype.card_perm]

private theorem w646512 {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ F) (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(discr F : ℚ)| ≤ |Algebra.discr ℚ b| := by
  let e := (integralBasis F).indexEquiv b
  let w858269 := (integralBasis F).reindex e
  let Q : Matrix ι ι ℤ := fun i j =>
    (RingOfIntegers.basis F).repr (⟨b j, hb j⟩ : 𝓞 F) (e.symm i)
  have hP : w858269.toMatrix b = Q.map (algebraMap ℤ ℚ) := by
    ext i j
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply, Matrix.map_apply]
    exact integralBasis_repr_apply (K := F) ⟨b j, hb j⟩ (e.symm i)
  have h1 := Algebra.discr_of_matrix_vecMul (A := ℚ) (⇑w858269) (w858269.toMatrix b)
  rw [w858269.toMatrix_map_vecMul b] at h1
  have h2 : Algebra.discr ℚ w858269 = (discr F : ℚ) := by
    rw [coe_discr, Basis.coe_reindex, Algebra.discr_reindex]
  have w557112 : (w858269.toMatrix b).det = (Q.det : ℚ) := by
    rw [hP, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hQ : Q.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ b
    rw [h1, h2, w557112, h0]
    simp
  rw [h1, h2, w557112]
  have hk : (1 : ℚ) ≤ (Q.det : ℚ) ^ 2 := by
    have h3 : (1 : ℚ) ≤ |(Q.det : ℚ)| := by exact_mod_cast Int.one_le_abs hQ
    nlinarith [sq_abs (Q.det : ℚ), abs_nonneg (Q.det : ℚ)]
  rw [abs_mul, abs_of_nonneg (sq_nonneg (Q.det : ℚ))]
  exact le_mul_of_one_le_left (abs_nonneg _) hk

private theorem w114896 {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ F)
    {x : ℝ} (hx : ∀ (τ : F →ₐ[ℚ] ℂ) i, ‖τ (b i)‖ ≤ x) :
    |((Algebra.discr ℚ b : ℚ) : ℝ)| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι) ^ 2 := by
  have hcard : Fintype.card ι = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis b]
  let e : ι ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  have hn : ‖algebraMap ℚ ℂ (Algebra.discr ℚ b)‖ = |((Algebra.discr ℚ b : ℚ) : ℝ)| := by
    rw [eq_ratCast, Complex.norm_ratCast]
  rw [← hn, h, norm_pow]
  gcongr
  exact w354460 _ fun i j => by
    simpa [Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix] using hx (e j) i

private def w119826 (v : FinitePlace F) : ℕ := Ideal.absNorm v.maximalIdeal.asIdeal

private theorem w164532 (v : FinitePlace F) : 1 < w119826 v :=
  NumberField.HeightOneSpectrum.one_lt_absNorm (v := v.maximalIdeal)

private theorem w849862 (v : FinitePlace F) : 1 < (w119826 v : ℝ) := by
  exact_mod_cast w164532 v

private theorem w846834 (v : FinitePlace F) {x : F} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = (w119826 v : ℝ) ^ k := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hx)]
  have key : ∀ z : ℤ, (((Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ^ z : NNReal) : ℝ) =
      (w119826 v : ℝ) ^ z := fun z => by
    rw [NNReal.coe_zpow, NNReal.coe_natCast]
    rfl
  exact ⟨_, key _⟩

private theorem w479527 (v : FinitePlace F) (m : ℕ) : v (m : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_natCast_le_one (K := F) (v := v.maximalIdeal) m

private theorem w851367 (v : FinitePlace F) :
    v (w119826 v : F) ≤ (w119826 v : ℝ)⁻¹ := by
  have hmem : ((w119826 v : ℕ) : 𝓞 F) ∈ v.maximalIdeal.asIdeal := Ideal.absNorm_mem _
  have hlt : v (w119826 v : F) < 1 := by
    have := (FinitePlace.norm_lt_one_iff_mem (K := F) (v := v.maximalIdeal) _).mpr hmem
    rw [FinitePlace.norm_embedding_eq, map_natCast] at this
    exact this
  have hq := w849862 v
  have w713276 : (w119826 v : F) ≠ 0 := Nat.cast_ne_zero.mpr (by have := w164532 v; omega)
  obtain ⟨k, hk⟩ := w846834 v w713276
  rw [hk] at hlt ⊢
  have hk' : k < 0 := by
    by_contra h
    have := one_le_zpow₀ hq.le (not_lt.mp h)
    linarith
  calc (w119826 v : ℝ) ^ k ≤ (w119826 v : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hq.le (by omega)
    _ = _ := zpow_neg_one _

private theorem w813617 {y : F} (hy : ∀ v : FinitePlace F, v y ≤ 1) :
    IsIntegral ℤ y := by
  obtain ⟨z, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) (K := F) y fun v => by
      have h := hy (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal (v := v))).mp (by exact_mod_cast h)
  exact RingOfIntegers.isIntegral_coe z

private theorem w071455 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) :
    1 ≤ w369295 v (Fin.cons 1 α : Fin (n + 1) → F) := by
  have := le_ciSup (Set.finite_range fun i => v ((Fin.cons 1 α : Fin (n + 1) → F) i)).bddAbove 0
  simpa [w369295] using this

private theorem w634876 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) (i : Fin n) :
    v (α i) ≤ w369295 v (Fin.cons 1 α : Fin (n + 1) → F) := by
  have := le_ciSup (Set.finite_range fun i => v ((Fin.cons 1 α : Fin (n + 1) → F) i)).bddAbove
    i.succ
  simpa [w369295] using this

private theorem w013234 (v : FinitePlace F) (y : ℝ) :
    ∃ e : ℕ, y ≤ (w119826 v : ℝ) ^ e :=
  (pow_unbounded_of_one_lt y (w849862 v)).imp fun _ h => h.le

private def w753257 {n : ℕ} (α : Fin n → F) (v : FinitePlace F) : ℕ := by
  classical
  exact Nat.find (w013234 v (w369295 v (Fin.cons 1 α : Fin (n + 1) → F)))

private theorem w336095 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) :
    w369295 v (Fin.cons 1 α : Fin (n + 1) → F) ≤ (w119826 v : ℝ) ^ w753257 α v := by
  unfold w753257
  exact Nat.find_spec (w013234 v _)

private theorem w473133 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) {k : ℕ}
    (hk : k < w753257 α v) : (w119826 v : ℝ) ^ k < w369295 v (Fin.cons 1 α : Fin (n + 1) → F) := by
  unfold w753257 at hk
  exact not_le.mp (Nat.find_min _ hk)

private theorem w500887 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) {k : ℕ}
    (hk : w369295 v (Fin.cons 1 α : Fin (n + 1) → F) ≤ (w119826 v : ℝ) ^ k) : w753257 α v ≤ k := by
  unfold w753257
  exact Nat.find_min' _ hk

private theorem w652943 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) :
    (w119826 v : ℝ) ^ w753257 α v ≤ w369295 v (Fin.cons 1 α : Fin (n + 1) → F) := by
  have hq := w849862 v
  rcases hk : w753257 α v with _ | k
  · simpa using w071455 v α
  · have w159613 := w473133 v α (k := k) (by omega)
    obtain ⟨j, hj⟩ :=
      exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 α : Fin (n + 1) → F) i))
    have hj' : w369295 v (Fin.cons 1 α : Fin (n + 1) → F) = v ((Fin.cons 1 α : Fin (n + 1) → F) j) :=
      hj.symm
    rw [hj'] at w159613 ⊢
    have hpos : (Fin.cons 1 α : Fin (n + 1) → F) j ≠ 0 := by
      intro h0
      rw [h0, map_zero] at w159613
      linarith [pow_pos (by linarith : (0 : ℝ) < w119826 v) k]
    obtain ⟨z, hz⟩ := w846834 v hpos
    rw [hz] at w159613 ⊢
    rw [← zpow_natCast] at w159613 ⊢
    have w881811 : (k : ℤ) < z := (zpow_lt_zpow_iff_right₀ hq).mp w159613
    exact zpow_le_zpow_right₀ hq.le (by push_cast; omega)

private theorem w385003 {n : ℕ} (α : Fin n → F) :
    (Function.mulSupport fun v : FinitePlace F =>
      w369295 v (Fin.cons 1 α : Fin (n + 1) → F)).Finite := by
  have hfin : (⋃ i : Fin n, {v : FinitePlace F | 1 < v (α i)}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases h : α i = 0
    · refine Set.Finite.subset Set.finite_empty fun v w573381 => ?_
      simp only [h, map_zero, Set.mem_ofPred_eq] at w573381
      linarith
    · exact Set.Finite.subset (FinitePlace.hasFiniteMulSupport h) fun v w573381 => ne_of_gt w573381
  refine hfin.subset fun v w573381 => ?_
  have h1 : 1 < w369295 v (Fin.cons 1 α : Fin (n + 1) → F) :=
    lt_of_le_of_ne (w071455 v α) (Ne.symm w573381)
  obtain ⟨j, hj⟩ :=
    exists_eq_ciSup_of_finite (f := fun i => v ((Fin.cons 1 α : Fin (n + 1) → F) i))
  unfold w369295 at h1
  rw [← hj] at h1
  refine Set.mem_iUnion.mpr ?_
  cases j using Fin.cases with
  | zero => simp at h1
  | succ i => exact ⟨i, by simpa using h1⟩

private def v198511 {n : ℕ} (α : Fin n → F) : ℕ :=
  ∏ v ∈ (w385003 α).toFinset, w119826 v ^ w753257 α v

private theorem w848220 {n : ℕ} (α : Fin n → F) : 0 < v198511 α :=
  Finset.prod_pos fun v _ => pow_pos (by have := w164532 v; omega) _

private theorem w741793 {n : ℕ} (α : Fin n → F) :
    (v198511 α : ℝ) ≤ ∏ᶠ v : FinitePlace F, w369295 v (Fin.cons 1 α : Fin (n + 1) → F) := by
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := (w385003 α).toFinset)
    (by simp)]
  unfold v198511
  push_cast
  exact Finset.prod_le_prod₀ (fun v _ => by positivity) (fun v _ => w652943 v α)

private theorem w860292 (v : FinitePlace F) {n : ℕ} (α : Fin n → F) :
    v (v198511 α : F) * (w119826 v : ℝ) ^ w753257 α v ≤ 1 := by
  classical
  by_cases w573381 : v ∈ (w385003 α).toFinset
  · obtain ⟨c', hc'⟩ : ∃ c' : ℕ, v198511 α = w119826 v ^ w753257 α v * c' :=
      ⟨_, by unfold v198511; rw [← Finset.mul_prod_erase _ _ w573381]⟩
    rw [hc', Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
    have h1 := w851367 v
    have h2 := w479527 v c'
    have hq := w849862 v
    have h0 : 0 ≤ v (w119826 v : F) := apply_nonneg v _
    calc v (w119826 v : F) ^ w753257 α v * v (c' : F) * (w119826 v : ℝ) ^ w753257 α v
        ≤ ((w119826 v : ℝ)⁻¹) ^ w753257 α v * 1 * (w119826 v : ℝ) ^ w753257 α v := by
          gcongr
      _ = 1 := by
          rw [mul_one, inv_pow, inv_mul_cancel₀ (by positivity)]
  · have hn : w369295 v (Fin.cons 1 α : Fin (n + 1) → F) = 1 := by
      simpa [Set.Finite.mem_toFinset, Function.mem_mulSupport] using w573381
    have he : w753257 α v = 0 := by
      have := w500887 v α (k := 0) (by simp [hn])
      omega
    rw [he, pow_zero, mul_one]
    exact w479527 v _

private theorem w671273 {n : ℕ} (α : Fin n → F) (i : Fin n) :
    IsIntegral ℤ ((v198511 α : F) * α i) := by
  apply w813617
  intro v
  rw [map_mul]
  have h1 := w860292 v α
  have h2 : v (α i) ≤ (w119826 v : ℝ) ^ w753257 α v :=
    (w634876 v α i).trans (w336095 v α)
  calc v (v198511 α : F) * v (α i) ≤ v (v198511 α : F) * (w119826 v : ℝ) ^ w753257 α v :=
        mul_le_mul_of_nonneg_left h2 (apply_nonneg v _)
    _ ≤ 1 := h1

omit [NumberField F] in
private theorem w838037 (w : InfinitePlace F) {n : ℕ} (α : Fin n → F) :
    1 ≤ w467041 w (Fin.cons 1 α : Fin (n + 1) → F) := by
  have := le_ciSup (Set.finite_range fun i => w ((Fin.cons 1 α : Fin (n + 1) → F) i)).bddAbove 0
  simpa [w467041] using this

omit [NumberField F] in
private theorem w302848 (w : InfinitePlace F) {n : ℕ} (α : Fin n → F) (i : Fin n) :
    w (α i) ≤ w467041 w (Fin.cons 1 α : Fin (n + 1) → F) := by
  have := le_ciSup (Set.finite_range fun i => w ((Fin.cons 1 α : Fin (n + 1) → F) i)).bddAbove
    i.succ
  simpa [w467041] using this

private theorem w285467 (w₀ : InfinitePlace F) {n : ℕ} (α : Fin n → F) :
    w467041 w₀ (Fin.cons 1 α : Fin (n + 1) → F) ≤
      ∏ w : InfinitePlace F, w467041 w (Fin.cons 1 α : Fin (n + 1) → F) ^ w.mult := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
  have h1 : (1 : ℝ) ≤ ∏ w ∈ Finset.univ.erase w₀,
      w467041 w (Fin.cons 1 α : Fin (n + 1) → F) ^ w.mult := by
    calc (1 : ℝ) = ∏ _w ∈ Finset.univ.erase w₀, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
          (fun w _ => one_le_pow₀ (w838037 w α))
  have h0 := w838037 w₀ α
  calc w467041 w₀ (Fin.cons 1 α : Fin (n + 1) → F)
      ≤ w467041 w₀ (Fin.cons 1 α : Fin (n + 1) → F) ^ w₀.mult :=
        le_self_pow₀ h0 InfinitePlace.mult_ne_zero
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (one_le_pow₀ h0)) h1

private theorem w557611 {n : ℕ} (α : Fin n → F) :
    1 ≤ ∏ w : InfinitePlace F, w467041 w (Fin.cons 1 α : Fin (n + 1) → F) ^ w.mult :=
  calc (1 : ℝ) = ∏ _w : InfinitePlace F, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun w _ => one_le_pow₀ (w838037 w α))

private theorem w524240 (τ : F →ₐ[ℚ] ℂ) {n : ℕ} (α : Fin n → F) :
    (v198511 α : ℝ) * w467041 (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F) ≤
      w126728 (Fin.cons 1 α : Fin (n + 1) → F) := by
  unfold w126728
  rw [mul_comm]
  exact mul_le_mul (w285467 _ α) (w741793 α) (Nat.cast_nonneg _)
    (zero_le_one.trans (w557611 α))

private theorem w492978 {n : ℕ} (α : Fin n → F) :
    1 ≤ w126728 (Fin.cons 1 α : Fin (n + 1) → F) := by
  unfold w126728
  have h1 := w557611 α
  have h2 : (1 : ℝ) ≤ ∏ᶠ v : FinitePlace F, w369295 v (Fin.cons 1 α : Fin (n + 1) → F) :=
    le_trans (Nat.one_le_cast.mpr (w848220 α)) (w741793 α)
  nlinarith

private def w748177 {n : ℕ} (α : Fin n → F) (k : ℕ) : Set F :=
  {x | ∃ l : List (Fin n), l.length ≤ k ∧ x = (l.map α).prod}

private theorem w716825 (τ : F →ₐ[ℚ] ℂ) {n : ℕ} (α : Fin n → F) (l : List (Fin n)) :
    ‖τ (l.map α).prod‖ ≤
      w467041 (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F) ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, norm_mul, List.length_cons, pow_succ']
    have ha : ‖τ (α a)‖ ≤ w467041 (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F) :=
      calc ‖τ (α a)‖ = (InfinitePlace.mk τ.toRingHom) (α a) := by rw [InfinitePlace.apply]; rfl
        _ ≤ _ := w302848 _ α a
    exact mul_le_mul ha ih (norm_nonneg _) (zero_le_one.trans (w838037 _ α))

private theorem w021484 {n : ℕ} (α : Fin n → F) (l : List (Fin n)) :
    IsIntegral ℤ ((v198511 α : F) ^ l.length * (l.map α).prod) := by
  induction l with
  | nil => simpa using isIntegral_one
  | cons a l ih =>
    have h : (v198511 α : F) ^ (a :: l).length * ((a :: l).map α).prod =
        ((v198511 α : F) * α a) * ((v198511 α : F) ^ l.length * (l.map α).prod) := by
      simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ]
      ring
    rw [h]
    exact (w671273 α a).mul ih

private theorem w966677 {n : ℕ} (α : Fin n → F)
    (hα : Algebra.adjoin ℚ (Set.range α) = ⊤) :
    Submodule.span ℚ (w748177 α (Module.finrank ℚ F - 1)) = ⊤ := by
  set W : ℕ → Submodule ℚ F := fun k => Submodule.span ℚ (w748177 α k) with hW
  have hmono : ∀ k, W k ≤ W (k + 1) := fun k =>
    Submodule.span_mono fun x ⟨l, hl, hx⟩ => ⟨l, by omega, hx⟩
  have w313712 : ∀ k, (1 : F) ∈ W k := fun k => Submodule.subset_span ⟨[], by simp, by simp⟩
  have hmul : ∀ k i, ∀ x ∈ W k, α i * x ∈ W (k + 1) := by
    intro k i x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, hl, rfl⟩ := hy
      exact Submodule.subset_span ⟨i :: l, by simp; omega, by simp⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  have w362117 : ∀ k, W (k + 1) = W k → W k = ⊤ := by
    intro k hk
    have key : ∀ y ∈ Algebra.adjoin ℚ (Set.range α), ∀ x ∈ W k, y * x ∈ W k := by
      intro y hy
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        intro x hx
        rw [← hk]
        exact hmul k i x hx
      | algebraMap r =>
        intro x hx
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact Submodule.smul_mem _ r hx
      | add y z _ _ hy hz =>
        intro x hx
        rw [add_mul]
        exact add_mem (hy x hx) (hz x hx)
      | mul y z _ _ hy hz =>
        intro x hx
        rw [mul_assoc]
        exact hy _ (hz x hx)
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Algebra.adjoin ℚ (Set.range α) := hα ▸ Algebra.mem_top
    simpa using key y hy 1 (w313712 k)
  have hrank : ∀ k, W k = ⊤ ∨ k + 1 ≤ Module.finrank ℚ (W k) := by
    intro k
    induction k with
    | zero =>
      right
      have w713276 : W 0 ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨1, w313712 0, one_ne_zero⟩
      have : Module.finrank ℚ (W 0) ≠ 0 := fun h => w713276 (Submodule.finrank_eq_zero.mp h)
      omega
    | succ k ih =>
      by_cases htop : W k = ⊤
      · left
        exact top_le_iff.mp (htop ▸ hmono k)
      rcases ih with h | h
      · exact absurd h htop
      by_cases heq : W (k + 1) = W k
      · exact absurd (w362117 k heq) htop
      right
      have hlt : W k < W (k + 1) := lt_of_le_of_ne (hmono k) (Ne.symm heq)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  rcases hrank (Module.finrank ℚ F - 1) with h | h
  · exact h
  · apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_le (W (Module.finrank ℚ F - 1))
    have h2 : Module.finrank ℚ F - 1 + 1 = Module.finrank ℚ F := Nat.sub_add_cancel hd
    refine le_antisymm h1 ?_
    calc Module.finrank ℚ F = Module.finrank ℚ F - 1 + 1 := h2.symm
      _ ≤ _ := h

theorem w230035 : w937905 w645293 := by
  intro n d F _ _ hd α hα
  classical
  have w579870 : 0 < d := hd ▸ Module.finrank_pos
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hadj : Algebra.adjoin ℚ (Set.range α) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x), hα, IntermediateField.top_toSubalgebra]
  have w029221 : Submodule.span ℚ (w748177 α m) = ⊤ := by
    have := w966677 α hadj
    rwa [hd, Nat.add_sub_cancel] at this
  obtain ⟨s, hs, w477261, hli⟩ := exists_linearIndependent ℚ (w748177 α m)
  have w487726 : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : s → F)) := by
    rw [Subtype.range_coe, w477261, w029221]
  let B := Basis.mk hli w487726
  haveI : Fintype s := @Fintype.ofFinite _ (Module.Finite.finite_basis B)
  have hcard : Fintype.card s = m + 1 := by rw [← hd, Module.finrank_eq_card_basis B]
  have hc : ((v198511 α : ℚ)) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (w848220 α).ne')
  let B' := B.isUnitSMul (w := fun _ => (v198511 α : ℚ) ^ m) (fun _ => hc.isUnit)
  have hB' : ∀ i, B' i = (v198511 α : F) ^ m * (i : F) := by
    intro i
    simp [B', B, Basis.isUnitSMul_apply, Basis.mk_apply, Algebra.smul_def]
  have hint : ∀ i, IsIntegral ℤ (B' i) := by
    intro i
    rw [hB']
    obtain ⟨l, hl, hx⟩ := hs i.2
    rw [hx, show m = (m - l.length) + l.length by omega, pow_add, mul_assoc]
    exact ((isIntegral_natCast _).pow _).mul (w021484 α l)
  set H := w126728 (Fin.cons 1 α : Fin (n + 1) → F) with w736681
  have hH : 1 ≤ H := w492978 α
  have w740289 : ∀ (τ : F →ₐ[ℚ] ℂ) i, ‖τ (B' i)‖ ≤ H ^ m := by
    intro τ i
    rw [hB']
    obtain ⟨l, hl, hx⟩ := hs i.2
    rw [hx, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    have hR := w838037 (InfinitePlace.mk τ.toRingHom) α
    calc (v198511 α : ℝ) ^ m * ‖τ (l.map α).prod‖
        ≤ (v198511 α : ℝ) ^ m *
            w467041 (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F) ^ m := by
          gcongr
          exact (w716825 τ α l).trans (pow_le_pow_right₀ hR hl)
      _ = ((v198511 α : ℝ) *
            w467041 (InfinitePlace.mk τ.toRingHom) (Fin.cons 1 α : Fin (n + 1) → F)) ^ m :=
          (mul_pow _ _ _).symm
      _ ≤ H ^ m := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hR))
          (w524240 τ α) m
  have h1 := w646512 B' hint
  have h2 := w114896 B' w740289
  rw [hcard] at h2
  have hD : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h3 : |(discr F : ℝ)| ≤ (((m + 1).factorial : ℝ) * (H ^ m) ^ (m + 1)) ^ 2 := by
    have h4 := h1
    rw [← Rat.cast_le (K := ℝ)] at h4
    push_cast at h4
    exact h4.trans h2
  have w152520 : 0 < H := zero_lt_one.trans_le hH
  have w463900 : Real.log |(discr F : ℝ)| ≤
      2 * (Real.log ((m + 1).factorial : ℝ) + ((m + 1 : ℝ) * m) * Real.log H) := by
    calc Real.log |(discr F : ℝ)|
        ≤ Real.log ((((m + 1).factorial : ℝ) * (H ^ m) ^ (m + 1)) ^ 2) := Real.log_le_log hD h3
      _ = _ := by
        rw [Real.log_pow, Real.log_mul (by positivity) (pow_pos (pow_pos w152520 _) _).ne',
          Real.log_pow, Real.log_pow]
        push_cast
        ring
  have hL : 0 ≤ Real.log H := Real.log_nonneg hH
  have hfac : Real.log ((m + 1).factorial : ℝ) ≤ (m + 1 : ℝ) * m := by
    have h4 : ((m + 1).factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
      exact_mod_cast Nat.factorial_le_pow (m + 1)
    have h5 : Real.log ((m + 1).factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) h4
    have w911673 : Real.log ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
      push_cast at this ⊢
      linarith
    push_cast at h5 w911673 ⊢
    have hm : (0 : ℝ) ≤ m + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left w911673 hm]
  have hh : w819823 α = Real.log H / (m + 1 : ℝ) := by
    simp only [w819823, v818239, hd, w736681]
    push_cast
    rfl
  rw [hh]
  unfold w645293
  push_cast
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w036682 : (2 : ℝ) * (m + 1) ^ 3 * (1 + Real.log H / (m + 1)) =
      2 * (m + 1) ^ 3 + 2 * (m + 1) ^ 2 * Real.log H := by
    field_simp
  rw [w036682]
  have hA : ((m + 1 : ℝ) * m) * Real.log H ≤ (m + 1) ^ 2 * Real.log H :=
    mul_le_mul_of_nonneg_right (by nlinarith) hL
  have hB : (m + 1 : ℝ) * m ≤ (m + 1) ^ 3 := by nlinarith
  linarith

end w439130.v447140.v804606
