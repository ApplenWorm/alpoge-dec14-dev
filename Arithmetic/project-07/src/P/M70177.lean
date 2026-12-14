module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open MvPolynomial
open scoped Polynomial

namespace w540810

def w806869 (n : ℕ) : Fin 2 → ℕ := ![n, 1]

theorem w296247 (n : ℕ) (m : Fin 2 →₀ ℕ) :
    wt (n : ℚ) m = ((Finsupp.weight (w806869 n) m : ℕ) : ℚ) := by
  simp [wt, Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, w806869]

def w244836 (n : ℕ) (a s : ℚ) : Fin 2 → w260135 := ![C s * X 0 + C a * X 1 ^ n, X 1]

def w218811 (n : ℕ) (a s : ℚ) : w260135 →ₐ[ℚ] w260135 := aeval (w244836 n a s)

def w721084 (n : ℕ) (a s : ℚ) : w260135 →ₐ[ℚ] w260135 :=
  aeval ![C s⁻¹ * X 0 - C (s⁻¹ * a) * X 1 ^ n, X 1]

def w576240 (n : ℕ) (a s : ℚ) (hs : s ≠ 0) : w260135 ≃ₐ[ℚ] w260135 :=
  AlgEquiv.ofAlgHom (w218811 n a s) (w721084 n a s)
    (by
      have h : C s * C s⁻¹ = (1 : w260135) := by rw [← C_mul, mul_inv_cancel₀ hs, C_1]
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp only [w218811, w721084, w244836, AlgHom.comp_apply, aeval_X, map_sub, map_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.coe_id, id_eq, aeval_C,
          algebraMap_eq, map_pow]
        linear_combination X 0 * h
      · simp [w218811, w721084, w244836])
    (by
      have h : C s * C s⁻¹ = (1 : w260135) := by rw [← C_mul, mul_inv_cancel₀ hs, C_1]
      refine MvPolynomial.algHom_ext fun i => ?_
      fin_cases i
      · simp only [w218811, w721084, w244836, AlgHom.comp_apply, aeval_X, map_add, map_mul,
          Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.coe_id, id_eq, aeval_C,
          algebraMap_eq, map_pow]
        linear_combination (X 0 - C a * X 1 ^ n) * h
      · simp [w218811, w721084, w244836])

theorem w540834 (n : ℕ) (a s : ℚ) (i : Fin 2) :
    IsWeightedHomogeneous (w806869 n) (w244836 n a s i) (w806869 n i) := by
  fin_cases i
  · have h1 := ((isWeightedHomogeneous_X ℚ (w806869 n) 1).pow n).C_mul a
    have h0 := (isWeightedHomogeneous_X ℚ (w806869 n) 0).C_mul s
    simp only [w806869, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      mul_one] at h0 h1
    exact h0.add h1
  · exact isWeightedHomogeneous_X ℚ (w806869 n) 1

theorem w739532 {w : Fin 2 → ℕ} (φ : Fin 2 → w260135)
    (hφ : ∀ i, IsWeightedHomogeneous w (φ i) (w i)) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    IsWeightedHomogeneous w (aeval φ (monomial m c)) (Finsupp.weight w m) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    algebraMap_eq]
  have hw : Finsupp.weight w m = 0 + (m 0 • w 0 + m 1 • w 1) := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
  rw [hw]
  exact (isWeightedHomogeneous_C w c).mul (((hφ 0).pow _).mul ((hφ 1).pow _))

theorem w596866 {w : Fin 2 → ℕ} (φ : Fin 2 → w260135)
    (hφ : ∀ i, IsWeightedHomogeneous w (φ i) (w i)) (d : ℕ) (g : w260135) :
    weightedHomogeneousComponent w d (aeval φ g) =
      aeval φ (weightedHomogeneousComponent w d g) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial m c =>
    rw [weightedHomogeneousComponent_of_mem (n := Finsupp.weight w m)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2
          (w739532 φ hφ m c)),
      weightedHomogeneousComponent_of_mem (n := Finsupp.weight w m)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2
          (isWeightedHomogeneous_monomial w m c rfl))]
    split_ifs <;> simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem w504817 (g : w260135) (n d : ℕ) :
    v859438 g n d = aeval ![(Polynomial.X : ℚ[X]), 1]
      (weightedHomogeneousComponent (w806869 n) d g) := by
  classical
  rw [weightedHomogeneousComponent_apply, map_sum, v859438]
  refine Finset.sum_congr ?_ fun m _ => ?_
  · ext m
    simp only [Finset.mem_filter, w296247, Nat.cast_inj]
  · rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    simp [Polynomial.C_mul_X_pow_eq_monomial]

theorem w629091 {g : w260135} {n : ℕ} {μ : ℚ} (h : v256876 g n μ) : ∃ d : ℕ, μ = d := by
  obtain ⟨m, -, hm⟩ := h.2
  exact ⟨_, hm.symm.trans (w296247 n m)⟩

theorem w177004 {w : Fin 2 → ℕ} {g : w260135} {d : ℕ}
    (h : weightedHomogeneousComponent w d g ≠ 0) :
    ∃ m ∈ g.support, Finsupp.weight w m = d := by
  classical
  obtain ⟨m, hm⟩ := ne_zero_iff.1 h
  rw [coeff_weightedHomogeneousComponent] at hm
  split_ifs at hm with hw
  · exact ⟨m, mem_support_iff.2 hm, hw⟩
  · exact absurd rfl hm

theorem w038510 {w : Fin 2 → ℕ} {g : w260135} {m : Fin 2 →₀ ℕ} (hm : m ∈ g.support) :
    weightedHomogeneousComponent w (Finsupp.weight w m) g ≠ 0 := by
  classical
  intro h
  have := congrArg (fun p : w260135 => p.coeff m) h
  simp only [coeff_weightedHomogeneousComponent, ite_true] at this
  exact mem_support_iff.1 hm (by simpa using this)

theorem w543954 {n : ℕ} {a s : ℚ} {g : w260135} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (w218811 n a s g).support) :
    ∃ m' ∈ g.support, Finsupp.weight (w806869 n) m' = Finsupp.weight (w806869 n) m := by
  classical
  apply w177004
  intro h0
  have hc := congrArg (fun p : w260135 => p.coeff m)
    (w596866 (w244836 n a s) (w540834 n a s)
      (Finsupp.weight (w806869 n) m) g)
  rw [coeff_weightedHomogeneousComponent, h0, map_zero] at hc
  exact mem_support_iff.1 hm (by simpa [w218811] using hc)

theorem w350143 {g : w260135} {n : ℕ} {μ a s : ℚ} (hs : s ≠ 0) (h : v256876 g n μ) :
    v256876 (w218811 n a s g) n μ := by
  classical
  refine ⟨fun m hm => ?_, ?_⟩
  · obtain ⟨m', hm', hw⟩ := w543954 hm
    rw [w296247, ← hw, ← w296247]
    exact h.1 m' hm'
  · obtain ⟨m₀, hm₀, hμ⟩ := h.2
    set d := Finsupp.weight (w806869 n) m₀
    have w713276 : w218811 n a s (weightedHomogeneousComponent (w806869 n) d g) ≠ 0 := by
      intro h0
      apply w038510 (w := w806869 n) hm₀
      exact (w576240 n a s hs).injective (h0.trans (map_zero _).symm)
    rw [w218811, ← w596866 _ (w540834 n a s)] at w713276
    obtain ⟨m, hm⟩ := ne_zero_iff.1 w713276
    rw [coeff_weightedHomogeneousComponent] at hm
    split_ifs at hm with hw
    · refine ⟨m, mem_support_iff.2 hm, ?_⟩
      rw [w296247, hw, ← hμ, w296247]
    · exact absurd rfl hm

theorem w768175 (g : w260135) (n d : ℕ) (a s : ℚ) :
    v859438 (w218811 n a s g) n d =
      (v859438 g n d).comp (Polynomial.C s * Polynomial.X + Polynomial.C a) := by
  rw [w504817, w504817, w218811,
    w596866 _ (w540834 n a s), Polynomial.comp_eq_aeval,
    ← AlgHom.comp_apply, comp_aeval, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext i
  fin_cases i <;> simp [w244836]

theorem w537730 (p : ℚ[X]) (a s : ℚ) (hs : s ≠ 0) :
    (p.comp (Polynomial.C s * Polynomial.X + Polynomial.C a)).natTrailingDegree =
      p.rootMultiplicity a := by
  rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree',
    Polynomial.rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ (isUnit_iff_ne_zero.2 hs)]
  simp

theorem w532214 (g : w260135) (lam μ a : ℚ) :
    v490912 g lam μ a = (v859438 g lam μ).rootMultiplicity a := by
  rw [v490912, Polynomial.eq_rootMultiplicity_map (algebraMap ℚ ℝ).injective a]
  simp

theorem w960092 (n : ℕ) (a s : ℚ) (g : w260135) :
    finSuccEquiv ℚ 1 (w218811 n a s g) = (finSuccEquiv ℚ 1 g).comp
      (Polynomial.C (C s) * Polynomial.X + Polynomial.C (C a * X 0 ^ n)) := by
  have hX1 : finSuccEquiv ℚ 1 (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl, finSuccEquiv_X_succ]
  have hC : ∀ r : ℚ, finSuccEquiv ℚ 1 (C r) = Polynomial.C (C r) := fun r => by
    rw [← algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply, algebraMap_eq]
  induction g using MvPolynomial.induction_on with
  | C r => rw [w218811, aeval_C, algebraMap_eq, hC, Polynomial.C_comp]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.add_comp]
  | mul_X p i hp =>
    rw [map_mul (w218811 n a s), map_mul (finSuccEquiv ℚ 1), map_mul (finSuccEquiv ℚ 1) p, hp,
      Polynomial.mul_comp]
    refine congrArg (HMul.hMul _) ?_
    fin_cases i
    · simp [w218811, w244836, hX1, hC, finSuccEquiv_X_zero]
    · simp [w218811, w244836, hX1]

theorem w733735 (n : ℕ) (a s : ℚ) (hs : s ≠ 0) (g : w260135) :
    (w218811 n a s g).degreeOf 0 = g.degreeOf 0 := by
  rw [← natDegree_finSuccEquiv, ← natDegree_finSuccEquiv, w960092,
    Polynomial.natDegree_comp, Polynomial.natDegree_linear (by simpa using hs), mul_one]

theorem w293716 {g : w260135} {μ : ℚ} (h : v256876 g 1 μ) : (g.totalDegree : ℚ) = μ := by
  have hsum : ∀ m : Fin 2 →₀ ℕ, ((m.sum fun _ e => e : ℕ) : ℚ) = wt 1 m := by
    intro m
    simp [wt, Finsupp.sum_fintype, Fin.sum_univ_two]
  obtain ⟨m₀, hm₀, hμ⟩ := h.2
  apply le_antisymm
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup g.support (support_nonempty.2
      (ne_zero_iff.2 ⟨m₀, mem_support_iff.1 hm₀⟩)) (fun m => m.sum fun _ e => e)
    rw [totalDegree, hmax, hsum]
    exact h.1 m hm
  · rw [← hμ, ← hsum]
    exact_mod_cast le_totalDegree hm₀

end w540810

open w540810 in
theorem w896313 : w574161 := by
  intro f n μ a s hf hn hs
  obtain ⟨d, rfl⟩ := w629091 hf
  refine ⟨w576240 n a s hs, fun z => ?_, w350143 hs hf, ?_, w733735 n a s hs f,
    fun h1 => ?_⟩
  · simp [w284285, ev, w576240, w218811, w244836]
  · change (v859438 (w218811 n a s f) n d).natTrailingDegree = _
    rw [w768175, w537730 _ _ _ hs, w532214]
  · subst h1
    have h1 := w350143 (a := a) hs hf
    rw [Nat.cast_one] at hf h1
    change (w218811 1 a s f).totalDegree = _
    exact_mod_cast (w293716 h1).trans (w293716 hf).symm

end w439130.v648205.w626428
