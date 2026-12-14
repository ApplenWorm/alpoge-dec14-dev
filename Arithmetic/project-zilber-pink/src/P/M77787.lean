import Mathlib

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w300739
open Finset Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing

theorem w891608 {n : ℕ} {K : Type} [Field K] [IsAlgClosed K] (O : Subring K) {A : Matrix (Fin n) (Fin n) K} (a : A ∈ O.matrix) {F : K[X]}
    (m : F.Monic) (z : aeval A F = 0) (h : ∀ μ, F.eval μ = 0 → μ ∈ O ∧ F.derivative.eval μ ≠ 0 ∧ (F.derivative.eval μ)⁻¹ ∈ O) :
    ∃ (S : Finset K) (p : K → Matrix (Fin n) (Fin n) K), ∑ μ ∈ S, p μ = 1 ∧ ∀ μ ∈ S, p μ ∈ O.matrix ∧ A * p μ = μ • p μ := by
  classical
  have s : F.Separable := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).2 fun μ => (ne_or_eq _ _).imp_right fun e => (h μ e).2.1
  obtain ⟨S, rfl⟩ : ∃ S : Finset K, F = Lagrange.nodal S id :=
    ⟨⟨F.roots, nodup_roots s⟩, (IsAlgClosed.splits F).eq_prod_roots_of_monic m⟩
  have c : ∀ x ∈ O, algebraMap K (Matrix (Fin n) (Fin n) K) x ∈ O.matrix := fun x m i j => by
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs
    exacts [m, zero_mem O]
  refine ⟨S, fun μ => aeval A (Lagrange.basis S id μ), ?_, fun μ q => ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | e
    · simpa using z.symm
    · rw [← map_sum, Lagrange.sum_basis (Set.injOn_id _) e, map_one]
  beta_reduce
  rw [Lagrange.nodal_eq_mul_nodal_erase q, map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero, ← Algebra.smul_def] at z
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div q, ← Lagrange.nodal_erase_eq_nodal_div q, map_mul, aeval_C]
  refine ⟨mul_mem (c _ ?_) (prod_induction _ (aeval A · ∈ O.matrix) (fun _ _ u v => by rw [map_mul]; exact mul_mem u v)
    (by rw [map_one]; exact one_mem _) fun ν u => ?_), by rw [← Algebra.smul_def, mul_smul_comm, z, smul_comm]; rfl⟩
  · rw [Lagrange.nodalWeight_eq_eval_derivative_nodal q]
    exact (h μ (Lagrange.eval_nodal_at_node (v := id) q)).2.2
  · rw [map_sub, aeval_X, aeval_C]
    exact sub_mem a (c _ (h ν (Lagrange.eval_nodal_at_node (v := id) (mem_of_mem_erase u))).1)
theorem unit' {l : ℕ} {ν : AbsoluteValue ℂ ℝ} (w173738 : IsNonarchimedean ν) (i : ∀ z, IsIntegral ℤ z → ν z ≤ 1) (l1 : ν l < 1) {f : ℤ[X]}
    (m : f.Monic) (s : (f.map (Int.castRingHom (ZMod l))).Separable) {μ : ℂ} (z : aeval μ f = 0) : ν μ ≤ 1 ∧ 1 ≤ ν (aeval μ f.derivative) := by
  obtain ⟨a, b, e⟩ := s
  obtain ⟨a, rfl⟩ := map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom _)) a
  obtain ⟨b, rfl⟩ := map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom _)) b
  obtain ⟨c, hc⟩ := (C_dvd_iff_dvd_coeff (l : ℤ) (1 - (a * f + b * f.derivative))).2 fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by
    rw [← eq_intCast (Int.castRingHom _), ← coeff_map, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      ← derivative_map, e, Polynomial.map_one, sub_self, coeff_zero])
  have k : ∀ q : ℤ[X], ν (aeval μ q) ≤ 1 := fun q => i _ (adjoin_le_integralClosure ⟨f, m, z⟩ (aeval_mem_adjoin_singleton ℤ μ))
  refine ⟨i _ ⟨f, m, z⟩, not_lt.1 fun u => ?_⟩
  have := congrArg (aeval μ) (eq_add_of_sub_eq hc)
  simp only [map_add, map_mul, map_one, z, mul_zero, zero_add, map_natCast] at this
  have w := w173738 (l * aeval μ c) (aeval μ b * aeval μ f.derivative)
  rw [← this, map_one, map_mul, map_mul] at w
  exact w.not_gt (max_lt (mul_lt_one_of_nonneg_of_lt_one_left (ν.nonneg _) l1 (k c)) (mul_lt_one_of_nonneg_of_lt_one_right (k b) (ν.nonneg _) u))
open LieAlgebra LieModule in
theorem v532100 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] {a x y : 𝔤} {μ : ℂ}
    (s : ∀ b : 𝔤, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0) (h : ∀ b : 𝔤, ⁅a, b⁆ = 0 → ∀ μ : ℂ, ∃ β : ℂ, ∀ x : 𝔤, ⁅a, x⁆ = μ • x → ⁅b, x⁆ = β • x) (m : μ ≠ 0)
    (x0 : x ≠ 0) (p : ⁅a, x⁆ = μ • x) (q : ⁅a, y⁆ = μ • y) : ∃ c : ℂ, c • x = y := by
  obtain ⟨H, hH⟩ : ∃ H : LieSubalgebra ℂ 𝔤, ∀ b, b ∈ H ↔ ⁅a, b⁆ = 0 := ⟨⟨(ad ℂ 𝔤 a).ker, fun {u v} (b : ⁅a, u⁆ = 0) (c : ⁅a, v⁆ = 0) =>
    show ⁅a, ⁅u, v⁆⁆ = 0 by rw [leibniz_lie, b, c, zero_lie, lie_zero, add_zero]⟩, fun _ => Iff.rfl⟩
  have a0 := (hH a).2 (lie_self a)
  haveI : IsLieAbelian H := ⟨fun u v => Subtype.ext (show ⁅u.1, v.1⁆ = 0 by
    obtain ⟨β, e⟩ := h u ((hH _).1 u.2) 0
    simp only [zero_smul, ← hH] at e
    rcases smul_eq_zero.1 ((e u u.2).symm.trans (lie_self _)) with z | z
    · rw [e v v.2, z, zero_smul]
    · rw [z, zero_lie])⟩
  haveI : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => (hH y).2 (s y ((hH _).1
    ((LieSubalgebra.mem_normalizer_iff' H y).1 m a a0)))) H.le_normalizer⟩
  choose χ e using fun b : H => h b ((hH _).1 b.2) μ
  have k : ∀ y, ⁅a, y⁆ = μ • y → y ∈ rootSpace H χ := fun y h => (mem_genWeightSpace _ _ _).2 fun b => ⟨1, by simpa [sub_eq_zero] using e b y h⟩
  exact Submodule.mem_span_singleton.1 ((IsKilling.toSubmodule_rootSpace_eq_span ⟨χ, fun z => x0 (z.le (k x p))⟩ (fun z => m
    ((smul_left_injective ℂ x0 (p.symm.trans (e ⟨a, a0⟩ x p))).trans (congrFun z _))) x x0 (k x p)).le (k y q))

variable {n l : ℕ} [Fact l.Prime]
theorem w873529 {m : ℕ} (h : ¬ l ∣ m) : ‖(m : ℚ_[l])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)
theorem w268944 (a : ℕ → ℕ → ℚ_[l]) (ln : 2 * (n + 1) < l)
    (h : ∀ c : ℕ, ‖∑ k ∈ range (n + 2), ∑ m ∈ range (n + 2), a k m * c ^ (k + m)‖ ≤ 1) : ‖a 1 0 + a 0 1‖ ≤ 1 := by
  obtain ⟨q, hq⟩ : ∃ q : ℚ_[l][X], q = ∑ k ∈ range (n + 2), ∑ m ∈ range (n + 2), C (a k m) * X ^ (k + m) := ⟨_, rfl⟩
  have d : q.degree < #(range l) := (degree_le_natDegree.trans_lt (Nat.cast_lt.2 ((show q.natDegree ≤ 2 * (n + 1) from hq ▸
    natDegree_sum_le_of_forall_le _ _ fun k u => natDegree_sum_le_of_forall_le _ _ fun m v => (natDegree_C_mul_X_pow_le _ _).trans (by
      rw [mem_range] at u v; omega)).trans_lt (ln.trans_eq (card_range l).symm))))
  have c : ∀ x : ℚ_[l], ‖x‖ ≤ 1 → C x ∈ liftsRing (PadicInt.subring l).subtype := fun x m => C_mem_lifts (PadicInt.subring l).subtype ⟨x, m⟩
  have : q ∈ liftsRing (PadicInt.subring l).subtype := by
    rw [Lagrange.eq_interpolate Nat.cast_injective.injOn d, Lagrange.interpolate_apply]
    refine sum_mem fun i u => mul_mem (c _ (by simpa only [hq, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X] using h i))
      (prod_mem fun j v => mul_mem (c _ ?_) (sub_mem (X_mem_lifts _) (c _ (IsUltrametricDist.norm_natCast_le_one _ j))))
    rw [mem_erase, mem_range] at v
    rw [mem_range] at u
    rcases le_total i j with w | w
    · rw [norm_inv, norm_sub_rev, ← Nat.cast_sub w, w873529 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)), inv_one]
    · rw [norm_inv, ← Nat.cast_sub w, w873529 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)), inv_one]
  obtain ⟨x, e⟩ := (lifts_iff_coeff_lifts q).1 this 1
  have z : q.coeff 1 = a 1 0 + a 0 1 := by
    simp only [hq, finset_sum_coeff, coeff_C_mul_X_pow, sum_range_succ' _ (n + 1), sum_range_succ' _ n, sum_add_distrib]
    simp [← add_assoc, add_eq_zero]
  exact z ▸ e ▸ x.2
theorem w902978 {M : Matrix (Fin n) (Fin n) ℚ_[l]} (h : ∀ i j, ‖M i j‖ ≤ 1) {k : ℕ} (h' : ∀ i j, ‖(M ^ k) i j‖ < 1) : ‖M.trace‖ < 1 := by
  obtain ⟨M, rfl⟩ : ∃ M' : Matrix (Fin n) (Fin n) ℤ_[l], PadicInt.Coe.ringHom.mapMatrix M' = M := ⟨.of fun i j => ⟨_, h i j⟩, rfl⟩
  rw [← map_pow] at h'
  have := (Matrix.isNilpotent_trace_of_isNilpotent (M := (IsLocalRing.residue ℤ_[l]).mapMatrix M) ⟨k, by
    rw [← map_pow]
    exact Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 (PadicInt.mem_nonunits.2 (h' i j))⟩).eq_zero
  rw [RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace] at this ⊢
  exact PadicInt.mem_nonunits.1 ((IsLocalRing.residue_eq_zero_iff _).1 this)
end w581521.w248003.w300739
