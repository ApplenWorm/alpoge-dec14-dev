import Mathlib
set_option autoImplicit false
noncomputable section
namespace w581521.w355979.w099478
open Polynomial Filter Topology IntermediateField
def w357546 (d : ℕ) (c : Fin d → ℤ) (M : ℤ) : ℤ[X] := ∏ i : Fin d, (X - C (M * (2 * (i : ℕ) + 2))) + ∑ i, C (c i) * X ^ (i : ℕ)
variable {d : ℕ} (c : Fin d → ℤ)
theorem w029398 {R : Type} [CommRing R] (M : ℤ) (x : R) :
    aeval x (w357546 d c M) = ∏ i : Fin d, (x - M * (2 * (i : ℕ) + 2)) + ∑ i, (c i : R) * x ^ (i : ℕ) := by
  simp [w357546, map_ofNat]
theorem w004423 (M : ℤ) : (w357546 d c M).Monic ∧ (w357546 d c M).natDegree = d := by
  have a := monic_prod_X_sub_C (fun i : Fin d => M * (2 * (i : ℕ) + 2)) Finset.univ
  have b : (∏ i : Fin d, (X - C (M * (2 * (i : ℕ) + 2)))).natDegree = d := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_fin]
  have e := degree_sum_fin_lt c
  rw [← (degree_eq_iff_natDegree_eq a.ne_zero).2 b] at e
  exact ⟨a.add_of_left e, (natDegree_add_eq_left_of_degree_lt e).trans b⟩
theorem w765246 : ∀ᶠ M : ℕ in atTop, ((w357546 d c M).aroots ℝ).toFinset.card = d := by
  have t : ∀ x : ℝ, Tendsto (fun M : ℕ => aeval (M * x) (w357546 d c M) / M ^ d) atTop (𝓝 (∏ i : Fin d, (x - (2 * (i : ℕ) + 2)))) := fun x => by
    have := (tendsto_finsetSum Finset.univ fun (i : Fin d) _ => (((tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) i.2).comp
      tendsto_natCast_atTop_atTop).const_mul (c i * x ^ (i : ℕ)))).const_add (∏ i : Fin d, (x - (2 * (i : ℕ) + 2)))
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun M p => ?_)
    have p' : (M : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 p.ne')
    simp only [w029398, Int.cast_natCast, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, add_div,
      mul_div_cancel_left₀ _ p', Finset.sum_div, Function.comp, mul_pow]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  have s : ∀ k : Fin d, (∏ i : Fin d, ((2 * (k : ℕ) + 1 : ℝ) - (2 * (i : ℕ) + 2))) * ∏ i : Fin d, ((2 * (k : ℕ) + 3 : ℝ) - (2 * (i : ℕ) + 2)) < 0 :=
    fun k => by
      rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      refine mul_neg_of_neg_of_pos (by ring_nf; norm_num) (Finset.prod_pos fun i m => ?_)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.ne_of_mem_erase m)) with l | l <;>
        have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt l) <;> push_cast at this <;> nlinarith
  filter_upwards [eventually_all.2 fun k => ((t _).mul (t _)).eventually_lt_const (s k), eventually_gt_atTop 0] with M h p
  have p' : (0 : ℝ) < M := Nat.cast_pos.2 p
  have : ∀ k : Fin d, ∃ x ∈ Set.Ioo (2 * (k : ℕ) + 1 : ℝ) (2 * (k : ℕ) + 3), aeval (M * x) (w357546 d c M) / M ^ d = 0 := fun k => by
    have w456038 : ContinuousOn (fun x : ℝ => aeval (M * x) (w357546 d c M) / M ^ d) (Set.Icc (2 * (k : ℕ) + 1) (2 * (k : ℕ) + 3)) :=
      (((w357546 d c M).continuous_aeval.comp (continuous_const.mul continuous_id)).div_const _).continuousOn
    rcases mul_neg_iff.1 (h k) with ⟨a, b⟩ | ⟨a, b⟩
    · exact intermediate_value_Ioo' (by linarith) w456038 ⟨b, a⟩
    · exact intermediate_value_Ioo (by linarith) w456038 ⟨a, b⟩
  choose x x1 w838305 using this
  have i : StrictMono fun k => M * x k := fun k l q => mul_lt_mul_of_pos_left (by
    have := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt (Fin.lt_def.1 q))
    push_cast at this
    linarith [(x1 k).2, (x1 l).1]) p'
  refine ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (w004423 c M).2.le))).antisymm
    ((Finset.card_fin d).ge.trans (Finset.card_le_card_of_injOn _ (fun k _ => ?_) i.injective.injOn))
  exact Multiset.mem_toFinset.2 (mem_aroots'.2 ⟨((w004423 c M).1.map _).ne_zero,
    (div_eq_zero_iff.1 (w838305 k)).resolve_right (pow_pos p' d).ne'⟩)
variable (ℓ : ℕ) [Fact ℓ.Prime]
theorem w305471 {E : Type} [NormedField E] [NormedAlgebra ℚ_[ℓ] E] {α : E} {g : ℤ_[ℓ][X]} (m : g.Monic) (z : aeval α (g.map (algebraMap ℤ_[ℓ] ℚ_[ℓ])) = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ f : ℤ[X], f.Monic ∧ f.natDegree = g.natDegree ∧ (f.aroots ℝ).toFinset.card = g.natDegree ∧ ‖aeval α f‖ < ε := by
  have k : Continuous fun c : Fin g.natDegree → ℤ_[ℓ] => ‖α ^ g.natDegree + ∑ i, algebraMap ℚ_[ℓ] E (c i).1 * α ^ (i : ℕ)‖ :=
    (continuous_const.add (continuous_finsetSum _ fun i _ => ((continuous_algebraMap ℚ_[ℓ] E).comp
      (continuous_subtype_val.comp (continuous_apply (A := fun _ => ℤ_[ℓ]) i))).mul continuous_const)).norm
  obtain ⟨c, hc⟩ := (DenseRange.piMap fun _ : Fin g.natDegree => PadicInt.denseRange_intCast (p := ℓ)).exists_mem_open
    (isOpen_lt k (continuous_const (y := ε))) ⟨fun i => g.coeff i, by
      rw [m.as_sum, Finset.sum_range] at z
      simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum, Polynomial.map_mul, map_C, map_add, map_pow, aeval_X,
        map_sum, map_mul, aeval_C] at z
      exact ((congrArg norm z).trans norm_zero).trans_lt e⟩
  have l1 : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
  have t : Tendsto (fun n : ℕ => (ℓ : E) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
    rw [← map_natCast (algebraMap ℚ_[ℓ] E), norm_algebraMap']; exact Padic.norm_p_lt_one)
  have u := ((tendsto_finsetProd Finset.univ fun (i : Fin g.natDegree) _ => (t.mul_const (2 * ((i : ℕ) : E) + 2)).const_sub α).add_const
    (∑ i, (c i : E) * α ^ (i : ℕ))).norm.eventually_lt_const (u := ε) (by simpa using hc)
  obtain ⟨n, a, b⟩ := (u.and ((tendsto_pow_atTop_atTop_of_one_lt l1).eventually (w765246 c))).exists
  exact ⟨_, (w004423 c _).1, (w004423 c _).2, b, by rw [w029398]; exact_mod_cast a⟩
theorem w618153 {E : Type} [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ_[ℓ] E] [IsKrasner ℚ_[ℓ] E]
    [Algebra ℤ_[ℓ] E] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] E] (Z : Set E) (fin : Z.Finite) : ∃ (f : ℤ[X]) (θ : E), f.Monic ∧ (f.aroots ℝ).toFinset.card = f.natDegree ∧
    f.eval₂ (Int.castRingHom E) θ = 0 ∧ Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) ∧ ∀ z ∈ Z, ∃ q : ℚ_[ℓ][X], aeval θ q = z := by
  have ii : ∀ x : E, IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral
  have := fin.to_subtype
  have : FiniteDimensional ℚ_[ℓ] (adjoin ℚ_[ℓ] Z) := finiteDimensional_adjoin fun x _ => ii x
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element ℚ_[ℓ] (adjoin ℚ_[ℓ] Z)
  have e1 : ℚ_[ℓ]⟮β.1⟯ = adjoin ℚ_[ℓ] Z := by rw [← lift_adjoin_simple, hβ, IntermediateField.lift_top]
  obtain ⟨y, w253539, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ_[ℓ] ℚ_[ℓ] _).2 (ii β.1).isAlgebraic).exists_integral_multiple
  have e2 : ℚ_[ℓ]⟮β.1⟯ ≤ ℚ_[ℓ]⟮y • β.1⟯ := adjoin_simple_le_iff.2 (by
    have := ℚ_[ℓ]⟮y • β.1⟯.smul_mem (x := (algebraMap ℤ_[ℓ] ℚ_[ℓ] y)⁻¹) (mem_adjoin_simple_self _ _)
    rwa [show (algebraMap ℤ_[ℓ] ℚ_[ℓ] y)⁻¹ • y • β.1 = β.1 by
      rw [← algebraMap_smul ℚ_[ℓ] y, inv_smul_smul₀ ((FaithfulSMul.algebraMap_eq_zero_iff ℤ_[ℓ] ℚ_[ℓ]).not.2 w253539)]] at this)
  have w694113 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[ℓ] hy
  generalize y • β.1 = α at hy e2 w694113
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 ((((minpoly ℚ_[ℓ] α).rootSet_finite E).subset
    (Set.sdiff_subset (t := {α}))).isClosed.isOpen_compl) α fun h => h.2 rfl
  obtain ⟨f, f1, f2, w207706, w816711⟩ := w305471 ℓ (minpoly.monic hy) (w694113 ▸ minpoly.aeval ℚ_[ℓ] α) (pow_pos ε0 (minpoly ℤ_[ℓ] α).natDegree)
  have w357546 := f1.map (algebraMap ℤ E)
  have sp := IsAlgClosed.splits (f.map (algebraMap ℤ E))
  obtain ⟨θ, t1, t2⟩ : ∃ θ ∈ (f.map (algebraMap ℤ E)).roots, ‖α - θ‖ < ε := by_contra fun n => w816711.not_ge (by
    rw [← eval_map_algebraMap, sp.eval_eq_prod_roots_of_monic w357546, ← f2, ← f1.natDegree_map (algebraMap ℤ E),
      sp.natDegree_eq_card_roots]
    simp only [not_exists, not_and, not_lt] at n
    generalize (f.map (algebraMap ℤ E)).roots = s at n
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
      exact mul_le_mul (n a (Multiset.mem_cons_self _ _)) (ih fun x m => n x (Multiset.mem_cons_of_mem m)) (pow_pos ε0 _).le (norm_nonneg _))
  have z : aeval θ f = 0 := (mem_aroots'.1 t1).2
  have w595371 : ℚ_[ℓ]⟮α⟯ ≤ ℚ_[ℓ]⟮θ⟯ := adjoin_simple_le_iff.2 (IsKrasner.krasner (Algebra.IsSeparable.isSeparable _ α) (IsAlgClosed.splits _) (ii θ)
    fun x c n => t2.trans_le (not_lt.1 fun q => hε (mem_ball_iff_norm'.2 q) ⟨(isConjRoot_iff_mem_minpoly_rootSet (ii α)).1 c, n.symm⟩))
  have := adjoin.finiteDimensional (ii θ)
  have dl := finrank_le_of_le_right w595371
  rw [adjoin.finrank (ii α), adjoin.finrank (ii θ), w694113, (minpoly.monic hy).natDegree_map, ← f2] at dl
  refine ⟨f, θ, f1, w207706.trans f2.symm, z, ?_, fun w m => ?_⟩
  · rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (ii θ)) (f1.map (Int.castRingHom ℚ_[ℓ]))
      (minpoly.dvd _ _ ((aeval_map_algebraMap ℚ_[ℓ] θ f).trans z)) (natDegree_map_le.trans dl)]
    exact minpoly.irreducible (ii θ)
  · have a : w ∈ ℚ_[ℓ]⟮θ⟯.toSubalgebra := w595371 (e2 (e1.ge (subset_adjoin _ _ m)))
    rwa [adjoin_simple_toSubalgebra_of_isAlgebraic (ii θ).isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at a
theorem w814886 (j : ℚ_[ℓ] →+* ℂ) (h : ∀ z : ℂ, ∃ p : ℚ_[ℓ][X], p ≠ 0 ∧ p.eval₂ j z = 0) (Z : Finset ℂ) : ∃ (f : ℤ[X]) (θ : ℂ), f.Monic ∧
    (f.aroots ℝ).toFinset.card = f.natDegree ∧ aeval θ f = 0 ∧ Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) ∧
      ∀ z ∈ Z, ∃ q : ℚ_[ℓ][X], q.eval₂ j θ = z := by
  let _ := j.toAlgebra
  have : IsAlgClosure ℚ_[ℓ] ℂ := ⟨inferInstance, ⟨h⟩⟩
  have e := IsAlgClosure.equiv ℚ_[ℓ] (PadicAlgCl ℓ) ℂ
  obtain ⟨f, θ, a, b, c, d, g⟩ := w618153 ℓ (e ⁻¹' Z) (Z.finite_toSet.preimage e.injective.injOn)
  refine ⟨f, e θ, a, b, ?_, d, fun z m => (g (e.symm z) (by simpa using m)).imp fun q k => ?_⟩
  · rw [aeval_def, Subsingleton.elim (algebraMap ℤ ℂ) ((e : PadicAlgCl ℓ →+* ℂ).comp (Int.castRingHom _))]
    exact (hom_eval₂ _ _ _ θ).symm.trans ((congrArg e c).trans (map_zero e))
  · exact (aeval_algHom_apply e θ q).trans ((congrArg e k).trans (e.apply_symm_apply z))
open Matrix in
theorem w939384 {f : ℤ[X]} (m : f.Monic) (r : (f.aroots ℝ).toFinset.card = f.natDegree) :
    ∃ (μ : Fin f.natDegree → Matrix (Fin f.natDegree) (Fin f.natDegree) ℤ) (u : Fin f.natDegree → ℤ)
      (w : Matrix (Fin f.natDegree) (Fin f.natDegree) ℤ), (∀ k l s, μ k s l = μ l s k) ∧ (∀ k l, μ k * μ l = ∑ s, μ k s l • μ s) ∧
      ∑ k, u k • μ k = 1 ∧ (∀ k, w * μ k = μ k * w) ∧ aeval w f = 0 ∧ (∀ k : Fin f.natDegree, w ^ (k : ℕ) *ᵥ u = Pi.single k 1) ∧
      PosDef (of fun k l => (((μ k * μ l).trace : ℤ) : ℝ)) := by
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin f.natDegree) ℤ (AdjoinRoot f), ∀ k, b k = AdjoinRoot.root f ^ (k : ℕ) :=
    ⟨(AdjoinRoot.powerBasis' m).basis, (AdjoinRoot.powerBasis' m).basis_eq_pow⟩
  have q : ∀ a, ∑ s, b.repr a s • Algebra.leftMulMatrix b (b s) = Algebra.leftMulMatrix b a := fun a => by
    simp only [← map_smul, ← map_sum, b.sum_repr]
  refine ⟨fun k => Algebra.leftMulMatrix b (b k), b.repr 1, Algebra.leftMulMatrix b (AdjoinRoot.root f), fun k l s => by
    simp only [Algebra.leftMulMatrix_eq_repr_mul, mul_comm], fun k l => by
    simp only [Algebra.leftMulMatrix_eq_repr_mul, q, map_mul], by rw [q, map_one], fun k => by rw [← map_mul, ← map_mul, mul_comm], by
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero], fun k => by
    rw [← map_pow, Algebra.leftMulMatrix_mulVec_repr, mul_one, ← hb, b.repr_self, Finsupp.single_eq_pi_single], ?_⟩
  have e := ((f.aroots ℝ).toFinset.equivFinOfCardEq r).symm
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin f.natDegree → AdjoinRoot f →+* ℝ, ∀ i, φ i (AdjoinRoot.root f) = e i :=
    ⟨fun i => AdjoinRoot.lift (algebraMap ℤ ℝ) (e i).1 (mem_aroots'.1 (Multiset.mem_toFinset.1 (e i).2)).2, fun i => AdjoinRoot.lift_root _⟩
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin f.natDegree) (Fin f.natDegree) ℝ, ∀ i k, V i k = φ i (b k) := ⟨of _, fun _ _ => rfl⟩
  have u : IsUnit V.det := by
    rw [show V = vandermonde fun i => (e i).1 from Matrix.ext fun i k => by rw [hV, hb, map_pow, hφ, vandermonde_apply]]
    exact (det_vandermonde_ne_zero_iff.2 (Subtype.val_injective.comp e.injective)).isUnit
  have t : ∀ a, (((Algebra.leftMulMatrix b a).trace : ℤ) : ℝ) = ∑ i, φ i a := fun a => by
    have : V * (Algebra.leftMulMatrix b a).map (Int.castRingHom ℝ) = diagonal (fun i => φ i a) * V := Matrix.ext fun i l => by
      rw [diagonal_mul, hV, ← map_mul, ← b.sum_repr (a * b l), map_sum, mul_apply]
      exact Finset.sum_congr rfl fun s _ => by
        rw [hV, map_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.smul_def, map_mul (φ i), eq_intCast, eq_intCast, map_intCast, mul_comm]
    refine (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).trans ?_
    rw [← trace_diagonal, ← mul_nonsing_inv_cancel_right V (diagonal _) u, ← this, trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u]
  rw [show (of fun k l => (((Algebra.leftMulMatrix b (b k) * Algebra.leftMulMatrix b (b l)).trace : ℤ) : ℝ)) = Vᴴ * V from
    Matrix.ext fun k l => by simp only [of_apply, ← map_mul (Algebra.leftMulMatrix b), t, mul_apply, conjTranspose_apply, hV, star_trivial, map_mul (φ _)]]
  exact .conjTranspose_mul_self _ (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u))
open Matrix in
theorem v537254 {F E : Type} [Field F] [Field E] [Algebra F E] {n m d : ℕ} {f : F[X]} (w097175 : f.Monic) (ir : Irreducible f) {θ : E}
    (z : aeval θ f = 0) (hd : f.natDegree = d) {O : Matrix (Fin m) (Fin m) F} {I : Matrix (Fin m) (Fin n) F}
    {S : Fin d → Matrix (Fin n) (Fin m) F} (r : aeval O f = 0) (t1 : ∑ k : Fin d, O ^ (k : ℕ) * I * S k = 1)
    (t2 : ∀ l k : Fin d, S l * (O ^ (k : ℕ) * I) = if l = k then 1 else 0) : ∃ Q : Matrix (Fin n) (Fin m) E,
      (∀ k : ℕ, Q * (O ^ k * I).map (algebraMap F E) = θ ^ k • 1) ∧ (∀ k : ℕ, Q * (O ^ k).map (algebraMap F E) = θ ^ k • Q) ∧
      (∀ (G₁ : Matrix (Fin m) (Fin m) F) (G : Matrix (Fin n) (Fin n) F), G₁ * I = I * G → G₁ * O = O * G₁ → Q * G₁.map (algebraMap F E) = G.map (algebraMap F E) * Q) ∧
      (∀ A : Matrix (Fin m) (Fin m) F, Q * A.map (algebraMap F E) = 0 → A = 0) ∧ ∀ P : Matrix (Fin n) (Fin n) E,
        (∀ a b, ∃ q : F[X], aeval θ q = P a b) → ∃ A : Matrix (Fin m) (Fin m) F, Q * A.map (algebraMap F E) = P * Q := by
  obtain rfl := hd
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ l : Fin f.natDegree, θ ^ (l : ℕ) • (S l).map (algebraMap F E) := ⟨_, rfl⟩
  have pm : ∀ {p : ℕ} (A : Matrix (Fin m) (Fin p) F), Q * A.map (algebraMap F E) =
      ∑ l : Fin f.natDegree, θ ^ (l : ℕ) • (S l * A).map (algebraMap F E) := fun A => by
    simp only [hQ, Matrix.sum_mul, Matrix.smul_mul, Matrix.map_mul]
  have w433707 : ∀ k : ℕ, Q * (O ^ k * I).map (algebraMap F E) = θ ^ k • 1 := fun k => by
    have l := natDegree_modByMonic_lt (X ^ k) w097175 ir.ne_one
    rw [pm, ← aeval_X_pow (R := F) O, ← aeval_modByMonic_eq_self_of_root r, aeval_eq_sum_range' l, ← aeval_X_pow (R := F) θ (n := k),
      ← aeval_modByMonic_eq_self_of_root z, aeval_eq_sum_range' l, Finset.sum_range, Finset.sum_range, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, t2, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ext a b
    simp only [Matrix.smul_apply, map_apply, one_apply, smul_eq_mul]
    split_ifs <;> simp [Algebra.smul_def, mul_comm]
  have ex : ∀ A A' : Matrix (Fin n) (Fin m) E, (∀ k : ℕ, A * (O ^ k * I).map (algebraMap F E) = A' * (O ^ k * I).map (algebraMap F E)) →
      A = A' := fun A A' h => by
    have := congrArg (algebraMap F E).mapMatrix t1
    rw [map_sum, map_one] at this
    rw [← Matrix.mul_one A, ← Matrix.mul_one A', ← this, Matrix.mul_sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [RingHom.mapMatrix_apply, Matrix.map_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have w244205 : ∀ k : ℕ, Q * (O ^ k).map (algebraMap F E) = θ ^ k • Q := fun k => ex _ _ fun l => by
    rw [Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc, ← pow_add, w433707, Matrix.smul_mul, w433707, smul_smul, pow_add]
  refine ⟨Q, w433707, w244205, fun G₁ G a b => ex _ _ fun k => ?_, fun A h => ?_, fun P h => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc, (Commute.pow_right b k).eq, Matrix.mul_assoc, a, ← Matrix.mul_assoc,
      Matrix.map_mul, ← Matrix.mul_assoc, w433707, Matrix.mul_assoc, w433707, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  · have li := linearIndependent_pow (K := F) θ
    rw [← minpoly.eq_of_irreducible_of_monic ir z w097175, Fintype.linearIndependent_iff] at li
    rw [← Matrix.one_mul A, ← t1, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_assoc, show S k * A = 0 from Matrix.ext fun a b => li (fun l => (S l * A) a b) (by
      have := congrFun₂ ((pm A).symm.trans h) a b
      rw [Matrix.sum_apply] at this
      exact (Finset.sum_congr rfl fun l _ => (Algebra.smul_def _ _).trans (mul_comm _ _)).trans this) k, Matrix.mul_zero]
  · have ad : ∀ P P' : Matrix (Fin n) (Fin n) E, (∃ A : Matrix (Fin m) (Fin m) F, Q * A.map (algebraMap F E) = P * Q) →
        (∃ A : Matrix (Fin m) (Fin m) F, Q * A.map (algebraMap F E) = P' * Q) →
          ∃ A : Matrix (Fin m) (Fin m) F, Q * A.map (algebraMap F E) = (P + P') * Q := fun P P' ⟨A, a⟩ ⟨A', a'⟩ =>
      ⟨A + A', by rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul, a, a']⟩
    have w959335 : ∃ A : Matrix (Fin m) (Fin m) F, Q * A.map (algebraMap F E) = (0 : Matrix (Fin n) (Fin n) E) * Q := ⟨0, by simp⟩
    rw [matrix_eq_sum_single P]
    refine Finset.sum_induction _ _ ad w959335 fun a _ => Finset.sum_induction _ _ ad w959335 fun b _ => ?_
    obtain ⟨q, e⟩ := h a b
    rw [← e]
    clear e
    induction q using Polynomial.induction_on' with
    | add p q x y => rw [map_add, single_add]; exact ad _ _ x y
    | monomial k c =>
      refine ⟨∑ l : Fin f.natDegree, O ^ (k + l) * I * (single a b c * S l), ?_⟩
      rw [← RingHom.mapMatrix_apply, map_sum, Matrix.mul_sum]
      conv_rhs => rw [hQ, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_mul, ← Matrix.mul_assoc, w433707, Matrix.map_mul, Matrix.map_single, aeval_monomial,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, mul_comm (algebraMap F E c), ← smul_eq_mul (θ ^ k), ← smul_single,
        Matrix.smul_mul, smul_smul, pow_add, mul_comm]
end w581521.w355979.w099478
