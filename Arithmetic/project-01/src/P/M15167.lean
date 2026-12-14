import P.M57288

namespace w595962

open Matrix Polynomial Finset

variable {κ : Type} [Fintype κ] {l : κ → ℝ} {χ : ℤ[X]} {t : ℕ}

open scoped MatrixOrder in
private theorem w463707 [DecidableEq κ] {h : Matrix κ κ ℤ} {P : Matrix κ κ ℝ} (hP : P.PosDef)
    (hh : (P * h.map ((↑) : ℤ → ℝ)).PosDef) : ∃ l : κ → ℝ, (∀ i, 0 < l i) ∧
      h.charpoly.map (algebraMap ℤ ℝ) = ∏ i, (X - C (l i)) ∧ (h.trace : ℝ) = ∑ i, l i := by
  obtain ⟨U, hU, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hP.inv.isStrictlyPositive
  have A := hh.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hU)
  have f : h.map ((↑) : ℤ → ℝ) = Uᴴ * (U * (P * h.map ((↑) : ℤ → ℝ))) := by
    rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, ← e,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hP.isUnit)]
  refine ⟨A.1.eigenvalues, A.eigenvalues_pos, ?_, ?_⟩
  · rw [← charpoly_map, show h.map (algebraMap ℤ ℝ) = _ from f, charpoly_mul_comm, A.1.charpoly_eq]
    rfl
  · exact (show (h.trace : ℝ) = (h.map ((↑) : ℤ → ℝ)).trace by simp [trace]).trans ((congrArg trace f).trans
      ((trace_mul_comm _ _).trans A.1.trace_eq_sum_eigenvalues))

omit [Fintype κ] in
private theorem w839294 (hl : ∀ i, 0 < l i) (s : Finset κ) (k : ℕ) :
    0 ≤ (∏ i ∈ s, (X + C (l i))).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => rw [prod_empty, coeff_one]; positivity
  | insert a s o ih =>
    rw [prod_insert o, add_mul, coeff_add, coeff_C_mul]
    refine add_nonneg ?_ (mul_nonneg (hl a).le (ih k))
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul]; exact ih k

private theorem w970788 (hl : ∀ i, 0 < l i) (hχ : χ.map (algebraMap ℤ ℝ) = ∏ i, (X - C (l i))) :
    ∃ (n : ℕ) (c : ℕ → ℕ) (E O : ℤ[X]), E = ∑ k ∈ range n, (if Even k then c k else 0) • X ^ k ∧
      O = ∑ k ∈ range n, (if Even k then 0 else c k) • X ^ k ∧ χ ∣ E - O ∧
      (∑ k ∈ range n, c k : ℕ) = ∏ i, (1 + l i) ∧ ∀ x : ℝ, aeval x (E + O) = ∏ i, (x + l i) := by
  set p : ℤ[X] := (-1) ^ Fintype.card κ * χ.comp (-X) with hp
  have m : p.map (algebraMap ℤ ℝ) = ∏ i, (X + C (l i)) := by
    rw [hp, Polynomial.map_mul, map_comp, hχ, Polynomial.prod_comp, ← card_univ, ← prod_const, Polynomial.map_prod,
      ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by simp [add_comm]
  have c (k) : ((p.coeff k).toNat : ℤ) = p.coeff k := Int.toNat_of_nonneg (by
    have := w839294 hl univ k
    rwa [← m, coeff_map, eq_intCast, Int.cast_nonneg_iff] at this)
  have s : p = ∑ k ∈ range (p.natDegree + 1), (p.coeff k).toNat • X ^ k :=
    p.as_sum_range_C_mul_X_pow.trans (sum_congr rfl fun k _ => by rw [nsmul_eq_mul, ← C_eq_natCast, c])
  have v (x : ℝ) : aeval x p = ∏ i, (x + l i) := by
    rw [← eval_map_algebraMap, m, eval_prod]
    simp
  refine ⟨p.natDegree + 1, fun k => (p.coeff k).toNat, _, _, rfl, rfl, ?_, ?_, fun x => ?_⟩
  · refine ⟨(-1) ^ Fintype.card κ, .trans ?_ (show p.comp (-X) = _ by simp [hp, comp_assoc, mul_comm])⟩
    rw [← sum_sub_distrib]
    conv_rhs => rw [s, Polynomial.sum_comp]
    refine sum_congr rfl fun k _ => ?_
    rcases k.even_or_odd with e | e
    · simp [e, e.neg_pow]
    · simp [Nat.not_even_iff_odd.2 e, e.neg_pow]
  · rw [← v]
    conv_rhs => rw [s]
    simp
  · rw [← v, ← sum_add_distrib]
    conv_rhs => rw [s]
    exact congrArg _ (sum_congr rfl fun k _ => by split_ifs <;> simp)

private theorem v151862 (hχ : χ.map (algebraMap ℤ ℝ) = ∏ i, (X - C (l i))) {E : ℤ[X]} {B : ℕ}
    (hE : ∀ i, 0 < aeval (l i) E ∧ aeval (l i) E ≤ B) :
    ∃ (D : ℕ) (u : ℤ[X]), 0 < D ∧ D ≤ B ^ Fintype.card κ ∧ χ ∣ E * u - D := by
  obtain ⟨a, u, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant χ E
    ((natDegree_map_eq_of_injective (algebraMap ℤ ℝ).injective_int χ).symm.trans (congrArg natDegree hχ)).le
    E.natDegree.le_succ (.inr E.natDegree.succ_ne_zero)
  have d := (natDegree_map_le (f := algebraMap ℤ ℝ)).trans E.natDegree.le_succ
  have r := resultant_map_map χ E (∏ i, (X - C (l i))).natDegree E.natDegree.succ (algebraMap ℤ ℝ)
  rw [hχ, resultant_prod_left _ _ _ _ (by simp) d, eq_intCast] at r
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ d, eval_map_algebraMap] at r
  generalize χ.resultant E _ _ = R at e r
  have p : 0 < R := Int.cast_pos.1 (r ▸ prod_pos fun i _ => (hE i).1)
  lift R to ℕ using p.le
  refine ⟨R, u, Int.natCast_pos.1 p, Nat.cast_le (α := ℝ).1 ?_, -a, ?_⟩
  · rw [← Int.cast_natCast, ← r, Nat.cast_pow, ← card_univ, ← prod_const]
    exact prod_le_prod₀ (fun i _ => (hE i).1.le) fun i _ => (hE i).2
  · rw [← C_eq_natCast, ← e]
    ring

theorem w805025 : ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (h : Matrix κ κ ℤ) (P : Matrix κ κ ℝ) (t : ℕ), Fintype.card κ ≤ t → P.PosDef →
    (P * h.map ((↑) : ℤ → ℝ)).PosDef → h.trace ≤ t → ∃ (r : ℕ) (q : Fin r → ℤ[X]), r ≤ (H t).factorial ∧
      ∑ i, aeval h (q i) * h * aeval h (q i) = (H t).factorial ^ 2 • 1 := by
  refine ⟨fun t => ((2 * t + 1) ^ t) ^ (t + 2), by fun_prop, fun κ _ _ h P t hκ hP hh ht => ?_⟩
  obtain ⟨l, hl, hχ, tr⟩ := w463707 hP hh
  obtain ⟨n, c, E, O, hE, hO, dvd, sc, v⟩ := w970788 hl hχ
  have lt (i) : l i ≤ t :=
    (single_le_sum (fun j _ => (hl j).le) (mem_univ i)).trans (tr.ge.trans (by exact_mod_cast ht))
  have w236842 (x : ℝ) (p : 0 < x) (q : x ≤ t + 1) : ∏ i, (x + l i) ≤ ((2 * t + 1) ^ t : ℕ) := by
    refine (prod_le_prod₀ (fun i _ => (add_pos p (hl i)).le) fun i _ => add_le_add q (lt i)).trans ?_
    rw [prod_const, card_univ]
    exact_mod_cast (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hκ)
  obtain ⟨D, u, D₀, hD, a, ha⟩ := v151862 (E := E) (B := (2 * t + 1) ^ t) hχ fun i => by
    obtain ⟨b, hb⟩ := dvd
    have z : aeval (l i) h.charpoly = 0 := by
      rw [← eval_map_algebraMap, hχ, eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    have e := congrArg (aeval (l i)) hb
    have f := v (l i)
    rw [map_mul, z, zero_mul, map_sub] at e
    rw [map_add] at f
    have := prod_pos fun j (_ : j ∈ univ) => add_pos (hl i) (hl j)
    constructor <;> linarith [w236842 _ (hl i) ((lt i).trans (by linarith))]
  have B₀ : 0 < (2 * t + 1) ^ t := by positivity
  obtain ⟨m, hm⟩ := Nat.dvd_factorial D₀ (hD.trans (Nat.pow_le_pow_right B₀ (hκ.trans (Nat.le_add_right t 2))))
  let w (x : range n × range n) : ℕ := (if Even x.1.1 then c x.1 else 0) * if Even x.2.1 then 0 else c x.2
  let q (j : Σ x, Fin (w x)) : ℤ[X] := (m : ℤ[X]) * u * X ^ ((j.1.1.1 + j.1.2.1) / 2)
  have e : ∑ j, q j * X * q j = ((m : ℤ[X]) * u) ^ 2 * (E * O) := by
    rw [Fintype.sum_sigma, hE, hO, ← sum_coe_sort (range n), ← sum_coe_sort (range n), sum_mul_sum, ← Fintype.sum_prod_type',
      mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [q, sum_const, card_univ, Fintype.card_fin, w]
    split_ifs with e₁ e₂ e₂
    · simp
    · obtain ⟨i, hi⟩ := e₁.add_odd (Nat.not_even_iff_odd.1 e₂)
      rw [smul_mul_smul_comm, ← pow_add, hi, show (2 * i + 1) / 2 = i by omega, mul_smul_comm]
      congr 1
      ring
    all_goals simp
  refine ⟨_, q ∘ (Fintype.equivFin _).symm, le_trans ?_ (Nat.self_le_factorial _), ?_⟩
  · have s : ∑ k ∈ range n, c k ≤ (2 * t + 1) ^ t :=
      Nat.cast_le (α := ℝ).1 (sc.trans_le (w236842 1 one_pos (by linarith [t.cast_nonneg (α := ℝ)])))
    rw [Fintype.card_sigma]
    refine (sum_le_sum (g := fun x : range n × range n => c x.1 * c x.2) fun x _ => ?_).trans ?_
    · rw [Fintype.card_fin]
      exact Nat.mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp)
    · rw [Fintype.sum_prod_type' (f := fun x y : range n => c x * c y), ← sum_mul_sum, sum_coe_sort, ← sq]
      exact (Nat.pow_le_pow_left s 2).trans (Nat.pow_le_pow_right B₀ (Nat.le_add_left 2 t))
  · obtain ⟨b, hb⟩ := dvd
    have f : ∑ j, q j * X * q j = ((D * m : ℕ) : ℤ[X]) ^ 2 +
        h.charpoly * ((m : ℤ[X]) ^ 2 * (a * (E * u + D) - u ^ 2 * E * b)) := by
      rw [e]
      push_cast
      linear_combination (m : ℤ[X]) ^ 2 * (E * u + D) * ha - (m : ℤ[X]) ^ 2 * u ^ 2 * E * hb
    have := congrArg (aeval h) f
    rw [map_add, map_mul, aeval_self_charpoly, zero_mul, add_zero, map_sum, map_pow, map_natCast] at this
    simp only [map_mul (aeval h) _ (q _), map_mul (aeval h) (q _), aeval_X] at this
    rw [hm, nsmul_eq_mul, mul_one, Nat.cast_pow, ← this]
    exact Equiv.sum_comp (Fintype.equivFin _).symm fun j => aeval h (q j) * h * aeval h (q j)

end w595962
