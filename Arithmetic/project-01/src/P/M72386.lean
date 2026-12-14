import P.M99403
set_option autoImplicit false

open MvPolynomial NumberField IsDedekindDomain Module
namespace w341306.w618655.w131583
theorem box {K : Type} [CommRing K] (n d : ℕ) (T : Finset K) : ∃ U : Finset (MvPolynomial (Fin n) K), U.card ≤ T.card ^ (d + 1) ^ n ∧
    ∀ P : MvPolynomial (Fin n) K, P.totalDegree ≤ d → (∀ α, P.coeff α ∈ T) → P ∈ U := by
  classical
  have j : Set.InjOn (fun (P : MvPolynomial (Fin n) K) (β : Fin n → Fin (d + 1)) => P.coeff (Finsupp.equivFunOnFinite.symm fun i => β i))
      {P | P.totalDegree ≤ d ∧ ∀ α, P.coeff α ∈ T} := fun P p Q q e => MvPolynomial.ext _ _ fun α => by
    by_cases h : ∀ i, α i ≤ d
    · simpa using congrFun e fun i => ⟨α i, Nat.lt_succ_of_le (h i)⟩
    · have z : ∀ R : MvPolynomial (Fin n) K, R.totalDegree ≤ d → R.coeff α = 0 := fun R r => notMem_support_iff.1 fun m =>
        h fun i => (monomial_le_degreeOf i m).trans ((degreeOf_le_totalDegree R i).trans r)
      rw [z P p.1, z Q q.1]
  have f := Set.Finite.of_injOn (fun P p => Fintype.mem_piFinset.2 fun _ => p.2 _) j (Fintype.piFinset fun _ : Fin n → Fin (d + 1) => T).finite_toSet
  refine ⟨f.toFinset, (Finset.card_le_card_of_injOn _ (t := Fintype.piFinset fun _ : Fin n → Fin (d + 1) => T) (fun P p => Fintype.mem_piFinset.2 fun _ => (f.mem_toFinset.1 p).2 _)
    (f.coe_toFinset.symm ▸ j)).trans_eq (by simp), fun P p q => f.mem_toFinset.2 ⟨p, q⟩⟩
theorem v952775 {n d r : ℕ} (h : 0 < r) : (d + 1) ^ n * (16 * r ^ 2) ≤ (2 * r) ^ ((n + d) * (n + d) + 4) := by
  rw [pow_add (2 * r), pow_mul, mul_pow 2 r 4]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left ((Nat.succ_le_of_lt (Nat.lt_pow_self (by omega))).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d n))) n).trans
    (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (Nat.le_add_right n d))) (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right h (by norm_num)))
theorem hom {K : Type} [CommRing K] {n d : ℕ} {F : MvPolynomial (Fin n) K} (h : F.IsHomogeneous d) (a : K) (g : Fin n → Fin n → K) :
    (C a * aeval (fun i => ∑ j, C (g i j) * X j) F : MvPolynomial (Fin n) K).totalDegree ≤ d :=
  ((h.aeval _ fun i => IsHomogeneous.sum _ _ 1 fun j _ => isHomogeneous_C_mul_X (g i j) j).C_mul a).totalDegree_le.trans_eq (one_mul d)
end w341306.w618655.w131583

theorem w341306.w618655.w042367 : w341306.w618655.w087046 → w341306.w618655.w024359 → w341306.w618655.w321121 → w341306.w618655.v028199 := by
  intro w537204 no ⟨G, cG, sz⟩
  refine ⟨fun σ => σ * σ + 4 + G σ, ((w537204 _ G).2 (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id Primrec.id) (Primrec.const 4)).to_comp cG).1, fun n d d3 K _ _ S => ?_⟩
  have w575353 : 0 < finrank ℚ K := finrank_pos
  have c1 : 1 ≤ w341306.w618655.v966035 S := (le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _)).trans
    (le_add_of_nonneg_right (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _))
  have w971503 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := G (n + d)) (show (1 : ℝ) ≤ 2 * finrank ℚ K by exact_mod_cast (show 1 ≤ 2 * finrank ℚ K by omega))) c1
  obtain ⟨T, w908345, hT⟩ := no K _ w971503
  obtain ⟨U, w441057, hU⟩ := w341306.w618655.w131583.box n d T
  refine ⟨U, (Nat.cast_le.2 w441057).trans ?_, fun F h o => (sz n d d3 K S F h o).imp fun a => Exists.imp fun g p => hU _ (w341306.w618655.w131583.hom h _ _) fun α => hT _ (p α)⟩
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) w908345 _).trans ((Real.exp_nat_mul _ _).ge.trans (Real.exp_le_exp.2 ?_))
  refine (mul_assoc _ _ _).ge.trans ((mul_le_mul_of_nonneg_right (b := ((d + 1) ^ n : ℕ) * (16 * (finrank ℚ K : ℝ) ^ 2)) (c := (2 * (finrank ℚ K : ℝ)) ^ ((n + d) * (n + d) + 4))
    (by exact_mod_cast w341306.w618655.w131583.v952775 w575353) (zero_le_one.trans w971503)).trans_eq ?_)
  rw [← mul_assoc, ← pow_add]
