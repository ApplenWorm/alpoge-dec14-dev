import P.M36082
import P.M35698

open MvPolynomial Height

namespace w439130.w733592.w973880

private theorem w477048 {σ E : Type} [Field E] [CharZero E] (t : σ → ℚ) (p : MvPolynomial σ ℚ) :
    ((MvPolynomial.eval t p : ℚ) : E) = MvPolynomial.aeval (fun j => (t j : E)) p := by
  rw [← eq_ratCast (algebraMap ℚ E), MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left,
    MvPolynomial.aeval_def]
  simp [Function.comp_def]

theorem w995688 {r : ℕ} (P : Polynomial (MvPolynomial (Fin r) ℚ)) (hP : P.Monic)
    (hd : 0 < P.natDegree) : ∃ A B : ℝ, 0 ≤ B ∧ ∀ (E : Type) [Field E] [CharZero E] [AdmissibleAbsValues E]
      (t₀ : Fin r → ℚ) (x : E), Polynomial.aeval x (P.map (MvPolynomial.eval t₀)) = 0 →
        logHeight₁ x ≤ totalWeight E * A + B * ∑ j, logHeight₁ (t₀ j : E) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, P.natDegree = N + 1 := ⟨P.natDegree - 1, by omega⟩
  choose A B hB h using fun j : Fin (N + 2) => w753478.w902832 (P.coeff j)
  refine ⟨Real.log (N + 1) + ∑ j, A j, ∑ j, B j, Finset.sum_nonneg fun j _ => hB j, fun E _ _ _ t₀ x hx => ?_⟩
  let c : Fin (N + 2) → E := fun j => ((MvPolynomial.eval t₀ (P.coeff j) : ℚ) : E)
  have w795580 : (P.map (MvPolynomial.eval t₀)).natDegree = N + 1 := by rw [hP.natDegree_map, hN]
  have hlead : P.coeff (N + 1) = 1 := hN ▸ hP.coeff_natDegree
  have hlast : c (Fin.last _) ≠ 0 := by simp [c, hlead]
  have hsum : ∑ j, c j * x ^ (j : ℕ) = 0 := by
    rw [Polynomial.aeval_eq_sum_range, w795580] at hx
    rw [Fin.sum_univ_eq_sum_range (fun i => ((MvPolynomial.eval t₀ (P.coeff i) : ℚ) : E) * x ^ i)]
    simpa [Polynomial.coeff_map, Rat.smul_def] using hx
  have h3 : ∀ j, logHeight₁ (c j) ≤ totalWeight E * A j + B j * ∑ k, logHeight₁ (t₀ k : E) := fun j => by
    simp only [c]
    rw [w477048]
    exact h j E fun k => (t₀ k : E)
  have h1 := w753478.w043190 c x hlast hsum
  have h2 := w753478.w243799 c
  have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h4
  rw [mul_add]
  linarith

private theorem w242572 {D : ℕ} {q : ℚ} (h : q.den ∣ D) : ∃ z : ℤ, (z : ℚ) = D * q := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨m * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private theorem w376017 {σ : Type} [Fintype σ] (p : MvPolynomial σ ℚ) (t : σ → ℚ) :
    |((MvPolynomial.eval t p : ℚ) : ℝ)| ≤
      (∑ s ∈ p.support, |((p.coeff s : ℚ) : ℝ)|) * (∏ k, max 1 |((t k : ℚ) : ℝ)|) ^ p.totalDegree := by
  rw [MvPolynomial.eval_eq', Rat.cast_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [Rat.cast_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Rat.cast_prod, Finset.abs_prod, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => ?_
  rw [Rat.cast_pow, abs_pow]
  calc |((t k : ℚ) : ℝ)| ^ s k ≤ (max 1 |((t k : ℚ) : ℝ)|) ^ s k :=
        pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
    _ ≤ (max 1 |((t k : ℚ) : ℝ)|) ^ p.totalDegree :=
        pow_le_pow_right₀ (le_max_left _ _)
          ((MvPolynomial.monomial_le_degreeOf k hs).trans (MvPolynomial.degreeOf_le_totalDegree p k))

private theorem w386287 (z : ℤ) : logHeight₁ (z : ℚ) = Real.log (max 1 |((z : ℚ) : ℝ)|) := by
  rw [Rat.logHeight₁_eq_log_max]
  congr 1
  simp [max_comm, Nat.cast_natAbs]

theorem w706114 {r : ℕ} (P : Polynomial (MvPolynomial (Fin r) ℚ)) (hP : P.Monic) :
    ∃ (D : ℕ) (K : ℝ), 0 < D ∧ ∀ t₀ : Fin r → ℤ, ∃ g : Polynomial ℤ, g.Monic ∧ g.natDegree = P.natDegree ∧
      (∀ (E : Type) [Field E] [CharZero E] (x : E),
        Polynomial.aeval x (P.map (MvPolynomial.eval fun j => (t₀ j : ℚ))) = 0 → Polynomial.aeval ((D : E) * x) g = 0) ∧
      ∀ i, |(g.coeff i : ℝ)| ≤ Real.exp (K * (1 + ∑ j, logHeight₁ (t₀ j : ℚ))) := by
  classical
  set n := P.natDegree with hn
  have hlead : P.coeff n = 1 := hP.coeff_natDegree
  let D : ℕ := ∏ i ∈ Finset.range (n + 1), ∏ s ∈ (P.coeff i).support, ((P.coeff i).coeff s).den
  have hD : 0 < D := Finset.prod_pos fun i _ => Finset.prod_pos fun s _ => Rat.den_pos _
  have hlift : ∀ i, ∃ Q : MvPolynomial (Fin r) ℤ, Q.map (Int.castRingHom ℚ) = C (D : ℚ) * P.coeff i := by
    intro i
    rw [← Set.mem_range, MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro q hq
    obtain ⟨s, hs, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hq
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at hs
    rw [MvPolynomial.coeff_C_mul]
    have hs' : s ∈ (P.coeff i).support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hs)
    have hi : i ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      by_contra hlt
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hlt)] at hs'
      simp at hs'
    obtain ⟨z, hz⟩ := w242572
      ((Finset.dvd_prod_of_mem (fun s => ((P.coeff i).coeff s).den) hs').trans
        (Finset.dvd_prod_of_mem (fun i => ∏ s ∈ (P.coeff i).support, ((P.coeff i).coeff s).den) hi))
    exact ⟨z, by rw [eq_intCast]; exact hz⟩
  choose Q hQ using hlift
  have w573381 : ∀ (t₀ : Fin r → ℤ) i, ((MvPolynomial.eval t₀ (Q i) : ℤ) : ℚ) =
      D * MvPolynomial.eval (fun j => (t₀ j : ℚ)) (P.coeff i) := by
    intro t₀ i
    have := congrArg (MvPolynomial.eval fun j => (t₀ j : ℚ)) (hQ i)
    rw [MvPolynomial.eval_map, map_mul, MvPolynomial.eval_C] at this
    rw [← this, ← eq_intCast (Int.castRingHom ℚ), MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_comp_left]
    simp [Function.comp_def]
  let S : ℕ → ℝ := fun i => ∑ s ∈ (P.coeff i).support, |(((P.coeff i).coeff s : ℚ) : ℝ)|
  let C₀ : ℝ := ∑ i ∈ Finset.range n, (D : ℝ) ^ n * D * S i + 1
  let Dg : ℕ := ∑ i ∈ Finset.range n, (P.coeff i).totalDegree
  have hS : ∀ i, 0 ≤ S i := fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC₀ : 1 ≤ C₀ := le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hS i))
  have hK : 0 ≤ Real.log C₀ + Dg := add_nonneg (Real.log_nonneg hC₀) (Nat.cast_nonneg _)
  refine ⟨D, Real.log C₀ + Dg, hD, fun t₀ => ?_⟩
  let a : ℕ → ℤ := fun i => (D : ℤ) ^ (n - 1 - i) * MvPolynomial.eval t₀ (Q i)
  have w795580 : (∑ i ∈ Finset.range n, Polynomial.C (a i) * Polynomial.X ^ i).degree < (n : WithBot ℕ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (a i) * Polynomial.X ^ i)]
    exact Polynomial.degree_sum_fin_lt _
  refine ⟨Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (a i) * Polynomial.X ^ i,
    Polynomial.monic_X_pow_add w795580, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  · intro E _ _ x hx
    rw [Polynomial.aeval_eq_sum_range, hP.natDegree_map, ← hn, Finset.sum_range_succ] at hx
    simp only [Polynomial.coeff_map, Rat.smul_def, hlead, map_one, Rat.cast_one, one_mul] at hx
    have key : ∀ i ∈ Finset.range n, ((a i : ℤ) : E) * ((D : E) * x) ^ i =
        (D : E) ^ n * (((MvPolynomial.eval (fun j => (t₀ j : ℚ)) (P.coeff i) : ℚ) : E) * x ^ i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have w731994 : ((MvPolynomial.eval t₀ (Q i) : ℤ) : E) =
          (D : E) * ((MvPolynomial.eval (fun j => (t₀ j : ℚ)) (P.coeff i) : ℚ) : E) := by
        rw [← Rat.cast_intCast, w573381]
        push_cast
        ring
      have w462571 : (D : E) ^ n = (D : E) ^ (n - 1 - i) * D * (D : E) ^ i := by
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      simp only [a]
      push_cast
      rw [w731994, w462571]
      ring
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, eq_intCast, map_intCast]
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow]
    linear_combination (D : E) ^ n * hx
  · intro i
    set L := ∑ j, logHeight₁ (t₀ j : ℚ) with w842274
    have hL : 0 ≤ L := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have w354342 : Real.exp (Real.log C₀ + Dg * L) ≤ Real.exp ((Real.log C₀ + Dg) * (1 + L)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (Real.log_nonneg hC₀) hL])
    have hcoeff : (Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.C (a i) * Polynomial.X ^ i).coeff i =
        (if i = n then 1 else 0) + if i ∈ Finset.range n then a i else 0 := by
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
    rw [hcoeff]
    by_cases hi : i < n
    · simp only [hi.ne, Finset.mem_range, hi, ↓reduceIte, zero_add]
      have w910205 : ((MvPolynomial.eval t₀ (Q i) : ℤ) : ℝ) =
          (D : ℝ) * ((MvPolynomial.eval (fun j => (t₀ j : ℚ)) (P.coeff i) : ℚ) : ℝ) := by
        rw [← Rat.cast_intCast, w573381]
        push_cast
        ring
      have w728137 : ∏ k, max 1 |(((t₀ k : ℤ) : ℚ) : ℝ)| = Real.exp L := by
        rw [w842274, Real.exp_sum]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [w386287, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
      have w000881 := w376017 (P.coeff i) (fun j => (t₀ j : ℚ))
      rw [w728137, ← Real.exp_nat_mul] at w000881
      have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
      have w793388 : (D : ℝ) ^ (n - 1 - i) ≤ (D : ℝ) ^ n := pow_le_pow_right₀ hD1 (by omega)
      have w691372 : (D : ℝ) ^ n * D * S i ≤ C₀ :=
        le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun i => (D : ℝ) ^ n * D * S i)
          (fun j _ => mul_nonneg (by positivity) (hS j)) (Finset.mem_range.mpr hi)) zero_le_one
      have hdi : ((P.coeff i).totalDegree : ℝ) * L ≤ Dg * L := by
        refine mul_le_mul_of_nonneg_right ?_ hL
        exact_mod_cast Finset.single_le_sum (f := fun i => (P.coeff i).totalDegree)
          (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
      calc |((a i : ℤ) : ℝ)|
          = (D : ℝ) ^ (n - 1 - i) * ((D : ℝ) * |((MvPolynomial.eval (fun j => (t₀ j : ℚ)) (P.coeff i) : ℚ) : ℝ)|) := by
            simp only [a]
            push_cast
            rw [w910205, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (D : ℝ) ^ (n - 1 - i)),
              abs_of_nonneg (Nat.cast_nonneg D)]
        _ ≤ (D : ℝ) ^ n * ((D : ℝ) * (S i * Real.exp ((P.coeff i).totalDegree * L))) :=
            mul_le_mul w793388 (mul_le_mul_of_nonneg_left w000881 (Nat.cast_nonneg D)) (by positivity) (by positivity)
        _ = ((D : ℝ) ^ n * D * S i) * Real.exp ((P.coeff i).totalDegree * L) := by ring
        _ ≤ C₀ * Real.exp (Dg * L) :=
            mul_le_mul w691372 (Real.exp_le_exp.mpr hdi) (Real.exp_pos _).le (by linarith)
        _ = Real.exp (Real.log C₀ + Dg * L) := by rw [Real.exp_add, Real.exp_log (by linarith)]
        _ ≤ _ := w354342
    · have hni : i ∉ Finset.range n := by simpa using hi
      simp only [hni, ↓reduceIte, add_zero]
      refine le_trans ?_ (Real.one_le_exp (mul_nonneg hK (by linarith)))
      split_ifs <;> simp

end w439130.w733592.w973880
