import P.M05916
set_option autoImplicit false

open MvPolynomial Finset Matrix
namespace w341306
namespace w971503
section
variable {k σ : Type} [Field k]
theorem w779923 (P : ℕ → MvPolynomial σ k → Prop) (u : σ → ℕ) (hC : ∀ a, P 0 (C a)) (hX : ∀ i, P (u i) (X i))
    (hM : ∀ W W' g g', P W g → P W' g' → P (W + W') (g * g')) (m : σ →₀ ℕ) (a : k) : P (Finsupp.weight u m) (monomial m a) := by
  induction m using Finsupp.induction_linear generalizing a with
  | zero => simpa using hC a
  | add m m' h h' => rw [map_add, ← mul_one a, ← monomial_mul_monomial]; exact hM _ _ _ _ (h _) (h' _)
  | single i n =>
    rw [Finsupp.weight_single, ← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => simpa using hC a
    | succ n ih => rw [pow_succ, ← mul_assoc, succ_nsmul]; exact hM _ _ _ _ ih (hX i)
theorem w942729 (P : MvPolynomial σ k → Prop) (h0 : P 0) (hA : ∀ g g', P g → P g' → P (g + g')) (g : MvPolynomial σ k)
    (h : ∀ m ∈ g.support, ∀ a, P (monomial m a)) : P g := by
  rw [g.as_sum]; exact Finset.sum_induction _ P hA h0 fun m hm => h m hm _
theorem w127315 (β : ℕ) (m : σ →₀ ℕ) : Finsupp.weight (fun _ => β) m = β * m.sum fun _ e => e := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_comm]
theorem w132972 {g : MvPolynomial σ k} {d : ℕ} (h : g.IsHomogeneous d) (β : ℕ) : g.IsWeightedHomogeneous (fun _ => β) (β * d) := fun m hm => by
  rw [w127315, ← h hm, show (1 : σ → ℕ) = fun _ => 1 from rfl, w127315, one_mul]
theorem top {g : MvPolynomial σ k} {d m : ℕ} (h : g.IsHomogeneous d) {c : σ → Polynomial k} (l : ∀ i, (c i).natDegree ≤ m) : (aeval c g).coeff (m * d) = eval (fun i => (c i).coeff m) g :=
  w942729 (fun g => (aeval c g).coeff (m * d) = eval (fun i => (c i).coeff m) g) (by simp) (fun _ _ a b => by simp [a, b]) g fun s hs a => w132972 h m (mem_support_iff.1 hs) ▸
    (w779923 (fun W g => (aeval c g).natDegree ≤ W ∧ (aeval c g).coeff W = eval (fun i => (c i).coeff m) g) (fun _ => m) (by simp) (by simpa using l)
      (fun _ _ _ _ s t => by rw [map_mul, map_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le s.1 t.1, s.2, t.2]; exact ⟨Polynomial.natDegree_mul_le_of_le s.1 t.1, rfl⟩) s a).2
theorem v113546 [Fintype σ] (c : σ → Polynomial k) (g : MvPolynomial σ k) : (aeval c g).derivative = ∑ i, (c i).derivative * aeval c (pderiv i g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ a b => simp [a, b, mul_add, sum_add_distrib]
  | mul_X g j a =>
    simp only [map_mul, aeval_X, Polynomial.derivative_mul, a, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, mul_add, sum_add_distrib, Pi.single_apply, sum_mul]
    rw [add_comm]
    congr 1
    · simp [apply_ite (aeval c), mul_comm]
    · exact sum_congr rfl fun _ _ => by ring
theorem pp (i j : σ) (g : MvPolynomial σ k) : pderiv i (pderiv j g) = pderiv j (pderiv i g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add _ _ a b => simp [a, b]
  | mul_X g l a =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, a, Pi.single_apply]
    split_ifs <;> simp [add_comm, add_left_comm]
theorem v015178 {R : Type} [Fintype R] [DecidableEq R] (v : σ → R → k) (h : ∀ y : R → k, (∀ α, ∑ r, v α r * y r = 0) → y = 0) : ∃ I : R → σ, (Matrix.of fun q r => v (I q) r).det ≠ 0 := by
  have t : ⊤ ≤ Submodule.span k (Set.range v) := by
    by_contra n
    obtain ⟨f, w085608, l⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 fun e => n e.ge)
    have z := h _ fun α => (f.pi_apply_eq_sum_univ (v α)).symm.trans (l (Submodule.subset_span ⟨α, rfl⟩))
    exact w085608 (LinearMap.ext fun x => (f.pi_apply_eq_sum_univ x).trans (sum_eq_zero fun r _ => by rw [congrFun z r, Pi.zero_apply, smul_zero]))
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' k v
  let e := (Pi.basisFun k R).indexEquiv (Module.Basis.mk li (t.trans s.ge))
  exact ⟨a ∘ e, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (li.comp e e.injective))).ne_zero⟩
end
variable {K : Type} [Field K] [CharZero K] {n e : ℕ} {G : Fin n → MvPolynomial (Fin n) K} {Y : Matrix (Fin n) (Fin n) K} (e2 : 2 ≤ e) (hG : ∀ i, (G i).IsHomogeneous e)
  (nz : ∀ x, (∀ i, eval x (G i) = 0) → x = 0) (h : ∀ l, ∑ i, (∑ j, Y i j • X j) * pderiv i (G l) = ∑ i, (-Y) i l • G i)
include e2 hG nz h
theorem v509967 [IsAlgClosed K] : ∃ m, Y ^ m = 0 := by
  have st (a : K) (r : Y.charpoly.IsRoot a) : Y.charpoly.IsRoot ((-e : ℤ) * a) := by
    rw [Polynomial.IsRoot, eval_charpoly] at r ⊢
    obtain ⟨v, v0, w573381⟩ := exists_mulVec_eq_zero_iff.2 r
    refine exists_vecMul_eq_zero_iff.1 ⟨fun i => eval v (G i), fun z => v0 (nz v (congrFun z)), funext fun l => ?_⟩
    have q (i) : ∑ j, Y i j * v j = a * v i := by
      have := congrFun w573381 i
      rw [sub_mulVec, scalar_apply, Pi.sub_apply, mulVec_diagonal] at this
      exact (sub_eq_zero.1 this).symm
    have s := congrArg (eval v) (h l)
    have t := congrArg (eval v) (hG l).sum_X_mul_pderiv
    simp only [map_sum, map_mul, smul_eval, eval_X, q, mul_assoc, ← mul_sum, Matrix.neg_apply, neg_mul, sum_neg_distrib, nsmul_eq_mul, map_natCast] at s t
    rw [vecMul_sub, scalar_apply, Pi.sub_apply, vecMul_diagonal, vecMul, dotProduct, sum_congr rfl fun i _ => mul_comm _ _]
    push_cast
    rw [Pi.zero_apply]
    linear_combination a * t - s
  have z (a : K) (r : Y.charpoly.IsRoot a) : a = 0 := by_contra fun a0 => Y.charpoly_monic.ne_zero (Polynomial.eq_zero_of_infinite_isRoot _
    (Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (((-e : ℤ) ^ m : ℤ) : K) * a) (fun m m' q => Int.pow_right_injective (a := -e) (by simp; omega)
      (Int.cast_injective (mul_right_cancel₀ a0 q))) fun m => by
        induction m with
        | zero => simpa using r
        | succ m ih => simpa only [pow_succ', Int.cast_mul, mul_assoc, Set.mem_ofPred] using st _ ih))
  have c := Y.aeval_self_charpoly
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic Y.charpoly_monic, Multiset.map_congr (g := fun _ => Polynomial.X) rfl fun a m => by simp [z a (Polynomial.isRoot_of_mem_roots m)]] at c
  exact ⟨_, by simpa using c⟩
theorem v105279 {k : ℕ} (w450000 : 0 < k) (z : Y ^ (k + 1) = 0) : Y ^ k = 0 := by
  refine ext_iff_mulVec.2 fun x => ?_
  let c (i) : Polynomial K := ∑ m ∈ range (k + 1), .monomial m ((m.factorial : K)⁻¹ * (Y ^ m *ᵥ x) i)
  have w085608 (m : ℕ) : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have hc (i m) : (c i).coeff m = (m.factorial : K)⁻¹ * (Y ^ m *ᵥ x) i := by
    simp only [c, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, sum_ite_eq', mem_range]
    split_ifs with l
    · rfl
    · simp [pow_eq_zero_of_le (not_lt.1 l) z]
  have d (i) : (c i).derivative = ∑ j, Y i j • c j := Polynomial.ext fun m => by
    have := w085608 m
    simp only [Polynomial.coeff_derivative, hc, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul, pow_succ', ← mulVec_mulVec, mul_left_comm (Y i _), ← mul_sum, Nat.factorial_succ]
    push_cast
    rw [mulVec, dotProduct]
    field_simp
  have w (m l) : Polynomial.derivative^[m] (aeval c (G l)) = ∑ i, ((-Y) ^ m) i l • aeval c (G i) := by
    have one (l) : (aeval c (G l)).derivative = ∑ i, (-Y) i l • aeval c (G i) := by simpa only [v113546, d, map_sum, map_mul, map_smul, aeval_X] using congrArg (aeval c) (h l)
    induction m with
    | zero => simp [one_apply]
    | succ m ih =>
      simp only [Function.iterate_succ_apply', ih, map_sum, map_smul, one, smul_sum, smul_smul, pow_succ', mul_apply, sum_smul]
      exact sum_comm.trans (by simp only [mul_comm])
  have t := nz _ fun l => (top (hG l) fun i => Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m (g : k < m) => (hc i m).trans (by simp [pow_eq_zero_of_le g z])).symm.trans (by
    have := congrArg (Polynomial.coeff · 0) (w (k * e) l)
    rw [neg_pow, pow_eq_zero_of_le (show k + 1 ≤ k * e by nlinarith) z] at this
    simpa [Polynomial.coeff_iterate_derivative, Nat.descFactorial_self, Nat.factorial_ne_zero] using this)
  exact funext fun i => by simpa [hc, w085608] using congrFun t i
theorem v665726 [IsAlgClosed K] : Y = 0 := by
  obtain ⟨m, z⟩ := v509967 e2 hG nz h
  replace z := pow_eq_zero_of_le m.le_succ z
  induction m with
  | zero => simpa using z
  | succ m ih => exact ih (v105279 e2 hG nz h m.succ_pos z)
omit e2 hG nz h in
theorem v044035 [IsAlgClosed K] {L : Type} [Field L] (φ : L →+* K) {d : ℕ} {F : MvPolynomial (Fin n) L} (d3 : 3 ≤ d) (hF : F.IsHomogeneous d)
    (s : ∀ x, eval₂ φ x F = 0 → (∀ i, eval₂ φ x (pderiv i F) = 0) → x = 0) : ∃ I : Fin n × Fin n → Fin n →₀ ℕ, (Matrix.of fun q (r : Fin n × Fin n) => (X r.2 * pderiv r.1 F).coeff (I q)).det ≠ 0 := by
  refine v015178 (fun α (r : Fin n × Fin n) => (X r.2 * pderiv r.1 F).coeff α) fun y hy => ?_
  have a : ∑ r : Fin n × Fin n, C (y r) * (X r.2 * pderiv r.1 F) = 0 := MvPolynomial.ext _ _ fun α => by simp only [coeff_sum, coeff_C_mul, mul_comm (y _)]; exact hy α
  have z := v665726 (G := fun i => pderiv i (map φ F)) (Y := .of fun i j => φ (y (i, j))) (show 2 ≤ d - 1 by omega) (fun i => (hF.map φ).pderiv) (fun x q => s x ?_ fun i => ?_) fun l => ?_
  · exact funext fun r => (map_eq_zero φ).1 (congrFun₂ z r.1 r.2)
  · have t := congrArg (eval x) (hF.map φ).sum_X_mul_pderiv
    simpa [q, eval_map, show d ≠ 0 by omega] using t
  · simpa only [pderiv_map, eval_map] using q i
  · have u := congrArg (map φ) a
    simp only [map_sum, map_mul, map_C, map_X, ← pderiv_map, map_zero] at u
    have t := congrArg (pderiv l) u
    simp only [map_sum, map_zero, C_mul', Derivation.map_smul, Derivation.leibniz, pderiv_X, smul_eq_mul, smul_add, sum_add_distrib, Fintype.sum_prod_type,
      Pi.single_apply, mul_ite, mul_one, mul_zero, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true, pp l] at t
    simpa only [sum_mul, smul_mul_assoc, of_apply, Matrix.neg_apply, neg_smul, sum_neg_distrib] using eq_neg_of_add_eq_zero_left t
end w971503
theorem w096806 : w711768 → v834856 := fun _ _ _ L _ _ _ d h s => w971503.v044035 (algebraMap L (AlgebraicClosure L)) d h (s _ _)
end w341306
