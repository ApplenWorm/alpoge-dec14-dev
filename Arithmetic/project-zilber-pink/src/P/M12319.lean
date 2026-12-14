import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w607465
open Matrix Polynomial
variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
theorem spec : μ ∈ spectrum ℂ A ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  exact ⟨fun h => h.exists_hasEigenvector.imp fun v k => ⟨k.2, k.apply_eq_smul⟩,
    fun ⟨v, z, e⟩ => Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, z⟩⟩
theorem w944230 (A : Matrix (Fin n) (Fin n) ℂ) : (spectrum ℂ A).ncard ≤ n := by
  classical
  refine (Set.ncard_le_ncard (t := A.charpoly.roots.toFinset) fun μ m => ?_).trans ?_
  · simpa [A.charpoly_monic.ne_zero] using mem_spectrum_iff_isRoot_charpoly.1 m
  · rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq (by simp))
theorem v122109 (c : A * B = B * A) (h : ∀ s : ℚ, (spectrum ℂ (A + (s : ℂ) • B)).ncard ≤ (spectrum ℂ A).ncard) :
    Set.InjOn Prod.fst {p : ℂ × ℂ | ∃ v, v ≠ 0 ∧ A *ᵥ v = p.1 • v ∧ B *ᵥ v = p.2 • v} := by
  generalize e : {p : ℂ × ℂ | ∃ v, v ≠ 0 ∧ A *ᵥ v = p.1 • v ∧ B *ᵥ v = p.2 • v} = P
  replace e := fun p => (Set.ext_iff.1 e p).symm
  have f : P.Finite := (A.finite_spectrum.prod B.finite_spectrum).subset fun p m => ((e p).1 m).elim fun v k =>
    ⟨spec.2 ⟨v, k.1, k.2.1⟩, spec.2 ⟨v, k.1, k.2.2⟩⟩
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (Set.infinite_range_of_injective (Rat.cast_injective (α := ℂ))).exists_notMem_finite
    ((f.prod f).image fun p => (p.1.1 - p.2.1) / (p.2.2 - p.1.2))
  refine Set.injOn_of_ncard_image_eq (le_antisymm (Set.ncard_image_le f) ((Set.ncard_le_ncard_of_injOn (fun p : ℂ × ℂ => p.1 + (s : ℂ) * p.2)
    (fun p m => ?_) (fun p m q m' k => ?_) (Matrix.finite_spectrum _)).trans ((h s).trans (Set.ncard_le_ncard (fun μ m => ?_) (f.image _))))) f
  · obtain ⟨v, z, a, b⟩ := (e p).1 m
    exact spec.2 ⟨v, z, by rw [add_mulVec, smul_mulVec, a, b, smul_smul, add_smul]⟩
  · have : q.2 - p.2 = 0 := by_contra fun n => hs ⟨(p, q), ⟨m, m'⟩, (div_eq_iff n).2 (by linear_combination k)⟩
    exact Prod.ext (by linear_combination k + s * this) (by linear_combination -this)
  · obtain ⟨v, z, a⟩ := spec.1 m
    let W := Module.End.eigenspace A.mulVecLin μ
    haveI : Nontrivial W := ⟨⟨v, Module.End.mem_eigenspace_iff.2 a⟩, 0, fun k => z (congrArg Subtype.val k)⟩
    obtain ⟨ν, k⟩ := Module.End.exists_eigenvalue (B.mulVecLin.restrict (p := W) fun y m => Module.End.mem_eigenspace_iff.2 (by
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, c, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ (Module.End.mem_eigenspace_iff.1 m)))
    obtain ⟨w, k⟩ := k.exists_hasEigenvector
    exact ⟨(μ, ν), (e _).2 ⟨w, fun q => k.2 (Subtype.ext q), Module.End.mem_eigenspace_iff.1 w.2, congrArg Subtype.val k.apply_eq_smul⟩, rfl⟩
theorem v407508 (d : ∀ M : Matrix (Fin n) (Fin n) ℂ, (∀ (ν : ℂ) v, B *ᵥ v = ν • v → M *ᵥ v = 0) → M = 0) (W : Submodule ℂ (Fin n → ℂ))
    (s : ∀ y ∈ W, B *ᵥ y ∈ W) (h : ∀ (ν : ℂ), ∀ v ∈ W, v ≠ 0 → B *ᵥ v = ν • v → ν = 0) : ∀ y ∈ W, B *ᵥ y = 0 := by
  have t : ⨆ ν, Module.End.genEigenspace B.mulVecLin ν 1 = ⊤ := by_contra fun n => by
    obtain ⟨f, z, l⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have := d (of fun _ j => f (Pi.single j 1)) fun ν v e => funext fun i => by
      have : f v = 0 := l (le_iSup (Module.End.genEigenspace B.mulVecLin · 1) ν (Module.End.mem_eigenspace_iff.2 e))
      rw [pi_eq_sum_univ' v] at this
      simpa [mulVec, dotProduct, mul_comm] using this
    exact z ((Pi.basisFun ℂ _).ext fun j => by simpa using congrFun (congrFun this j) j)
  change W ≤ LinearMap.ker B.mulVecLin
  rw [Submodule.eq_iSup_inf_genEigenspace 1 s t]
  refine iSup_le fun ν v m => (Module.End.mem_eigenspace_iff.1 m.2).trans ?_
  exact smul_eq_zero.2 (or_iff_not_imp_right.2 fun z => h ν v m.1 z (Module.End.mem_eigenspace_iff.1 m.2))
theorem v224196 {U : Submodule ℚ (Fin n → ℚ)} {P Q : MvPolynomial (Fin n) ℚ} (p : ∃ a ∈ U, MvPolynomial.eval a P ≠ 0)
    (q : ∃ a ∈ U, MvPolynomial.eval a Q ≠ 0) : ∃ a ∈ U, MvPolynomial.eval a (P * Q) ≠ 0 := by
  obtain ⟨a, m, p⟩ := p
  obtain ⟨b, m', q⟩ := q
  have e (s : ℚ) (R) : eval s (MvPolynomial.aeval (fun i => C (a i) + X * C (b i - a i)) R) = MvPolynomial.eval (a + s • (b - a)) R := by
    induction R using MvPolynomial.induction_on <;> simp_all
  by_contra c
  have : MvPolynomial.aeval (fun i => C (a i) + X * C (b i - a i)) (P * Q) = 0 := Polynomial.funext fun s => by
    rw [e, eval_zero]; exact by_contra fun n => c ⟨_, add_mem m (U.smul_mem s (sub_mem m' m)), n⟩
  rw [map_mul, mul_eq_zero] at this
  exact this.elim (fun z => p (by simpa using (z ▸ e 0 P :).symm)) fun z => q (by simpa using (z ▸ e 1 Q :).symm)
theorem w045055 {σ : Type} [Finite σ] (𝒬 : Set (MvPolynomial σ ℤ)) : ∃ s : Finset (MvPolynomial σ ℤ), ↑s ⊆ 𝒬 ∧
    ∀ x : σ → ℂ, (∀ Q ∈ s, MvPolynomial.aeval x Q = 0) → ∀ Q ∈ 𝒬, MvPolynomial.aeval x Q = 0 := by
  obtain ⟨s, a, b⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒬).1 (IsNoetherian.noetherian (Ideal.span 𝒬))
  exact ⟨s, a, fun x h Q m => (Ideal.span_le (I := RingHom.ker (MvPolynomial.aeval x))).2 h (b.le (Submodule.subset_span m))⟩
theorem v709014 {δ : Matrix (Fin n) (Fin n) ℚ} (h : ∀ r : ℚ[X], (∀ μ : ℂ, aeval μ (minpoly ℚ δ) = 0 → aeval μ r = 0) → aeval δ r = 0) :
    (minpoly ℚ δ).Separable := by
  obtain ⟨r, k, s, -, q, e⟩ := exists_squarefree_dvd_pow_of_ne_zero (minpoly.ne_zero_of_finite ℚ δ)
  exact PerfectField.separable_iff_squarefree.2 (s.squarefree_of_dvd (minpoly.dvd ℚ δ (h r fun μ z =>
    eq_zero_of_pow_eq_zero (n := k) (by rw [← map_pow, e, map_mul, z, zero_mul]))))
theorem v957260 {ι : Type} [Fintype ι] {p : ℚ[X]} (z : p ≠ 0) {f : ι → ℂ} (i : Function.Injective f) (h : ∀ j, aeval (f j) p = 0) :
    Fintype.card ι ≤ p.natDegree := by
  rw [← natDegree_map (algebraMap ℚ ℂ)]
  exact not_lt.1 fun l => (Polynomial.map_ne_zero z) (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ i (fun j => by rw [eval_map_algebraMap, h]) l)
end w581521.w209888.w607465
