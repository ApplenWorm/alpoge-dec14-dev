import P.M10391

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140 MvPolynomial

def w505077 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F



private def w569179 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1]

private def w201382 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![C (a : ℚ) * X 0 + C (b : ℚ) * X 1, C (c : ℚ) * X 0 + C (e : ℚ) * X 1]

private def w379542 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![(C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (e : ℚ) * X 0 - C (b : ℚ) * X 1),
    (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (a : ℚ) * X 1 - C (c : ℚ) * X 0)]

private theorem w195305 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    w505077 a b c e F = aeval (w569179 a b c e) F := rfl

private theorem w741659 (g : Fin 2 → ℤ) (h : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (P : MvPolynomial (Fin 2) ℤ) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem w316350 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    w206100 (w505077 a b c e F) x y = w206100 F (a * x + b * y) (c * x + e * y) := by
  unfold w206100
  have w573381 : (fun l => eval ![x, y] (w569179 a b c e l)) = ![a * x + b * y, c * x + e * y] := by
    funext i
    fin_cases i <;> simp [w569179]
  rw [w195305, w741659, w573381]

private theorem w979820 {R G : Type*} [CommRing R] [FunLike G R R] [RingHomClass G
    R R]
    (f g : G) (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p) {P : R} (hP : Squarefree P) :
    Squarefree (f P) := by
  unfold Squarefree at hP ⊢
  intro y hy
  have h1 : g y * g y ∣ P := by
    obtain ⟨z, hz⟩ := hy
    exact ⟨g z, by rw [← map_mul, ← map_mul, ← hz, hgf]⟩
  have h2 := (hP _ h1).map f
  rwa [hfg] at h2

private theorem w611548 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom ℚ) (w505077 a b c e F) = aeval (w201382 a b c e) (map (Int.castRingHom ℚ)
        F) := by
  have hvw : ∀ i, map (Int.castRingHom ℚ) (w569179 a b c e i) = w201382 a b c e i := by
    intro i
    fin_cases i <;> simp [w569179, w201382]
  rw [w195305]
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, map_X, hp, hvw]

theorem w419824 {d : ℕ} {a b c e : ℤ} {F : MvPolynomial (Fin 2) ℤ}
    (w557112 : a * e - b * c = 1 ∨ a * e - b * c = -1) (hF : w000119 d F) : w000119 d (w505077 a
        b c e F) := by
  refine ⟨?_, ?_⟩
  · have w573381 : ∀ i, (w569179 a b c e i).IsHomogeneous 1 := by
      intro i
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)
      · exact (isHomogeneous_C_mul_X c 0).add (isHomogeneous_C_mul_X e 1)
    have h := hF.1.eval₂ (algebraMap ℤ (MvPolynomial (Fin 2) ℤ)) (w569179 a b c e)
      (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ _) w573381
    rw [one_mul] at h
    rw [w195305, aeval_def]
    exact h
  · have hz : (a * e - b * c) ^ 2 = 1 := by
      rcases w557112 with h | h <;> rw [h] <;> norm_num
    have hq : ((a : ℚ) * e - b * c) ^ 2 = 1 := by exact_mod_cast hz
    have hD : (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ) : MvPolynomial (Fin 2) ℚ) ^ 2 = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_pow, hq, map_one]
    have e1 : ∀ p, aeval (w201382 a b c e) (aeval (w379542 a b c e) p) = p := by
      have h : (aeval (w201382 a b c e)).comp (aeval (w379542 a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (w201382 a b c e) (aeval (w379542 a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [w201382, w379542, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (w201382 a b c e) (aeval (w379542 a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [w201382, w379542, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    have e2 : ∀ p, aeval (w379542 a b c e) (aeval (w201382 a b c e) p) = p := by
      have h : (aeval (w379542 a b c e)).comp (aeval (w201382 a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (w379542 a b c e) (aeval (w201382 a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [w201382, w379542, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (w379542 a b c e) (aeval (w201382 a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [w201382, w379542, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    rw [w611548]
    exact w979820 (aeval (w201382 a b c e)) (aeval (w379542 a b c e))
      e1 e2 hF.2

private theorem w199718 (p : MvPolynomial (Fin 2) ℤ) : 0 ≤ w859874 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem w095030 {p : MvPolynomial (Fin 2) ℤ} {S : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ S) : w859874 p = ∑ m ∈ S, |(p.coeff m : ℝ)| := by
  unfold w859874
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem w472870 (p q : MvPolynomial (Fin 2) ℤ) : w859874 (p + q) ≤ w859874 p + w859874 q := by
  rw [w095030 (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    w095030 (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    w095030 (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem w154911 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    w859874 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w859874 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w859874]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w472870 _ _).trans (add_le_add le_rfl ih)

private theorem w673925 (s : Fin 2 →₀ ℕ) (c : ℤ) : w859874 (monomial s c) ≤ |(c : ℝ)| := by
  rw [w095030 MvPolynomial.support_monomial_subset]
  simp

private theorem w578213 (p q : MvPolynomial (Fin 2) ℤ) : w859874 (p * q) ≤ w859874 p * w859874 q := by
  have hpq : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) :=
      by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hpq]
  calc w859874 (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j))
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, w859874 (monomial (i + j) (p.coeff i * q.coeff j)) :=
        (w154911 _ _).trans (Finset.sum_le_sum fun i _ => w154911 _ _)
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, |(p.coeff i : ℝ)| * |(q.coeff j : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (w673925 _ _).trans (le_of_eq ?_)
        rw [Int.cast_mul, abs_mul]
    _ = w859874 p * w859874 q := by simp only [w859874, Finset.sum_mul_sum]

private theorem w232079 : w859874 (1 : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
  have h : (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 := by rw [← C_1, C_apply]
  rw [h]
  exact (w673925 _ _).trans (by simp)

private theorem w862348 (p : MvPolynomial (Fin 2) ℤ) (k : ℕ) : w859874 (p ^ k) ≤ w859874 p ^ k := by
  induction k with
  | zero => simpa using w232079
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w578213 _ _).trans (mul_le_mul_of_nonneg_right ih (w199718 _))

private theorem w598757 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    w859874 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, w859874 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w232079
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (w578213 _ _).trans (mul_le_mul_of_nonneg_left ih (w199718 _))

private theorem w418231 (c : ℤ) (p : MvPolynomial (Fin 2) ℤ) : w859874 (C c * p) ≤ |(c : ℝ)| * w859874 p
    :=
  (w578213 _ _).trans (mul_le_mul_of_nonneg_right (by rw [C_apply]; exact w673925 _ _)
      (w199718 _))

private theorem w102030 (a b : ℤ) :
    w859874 (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℤ) ≤ |(a : ℝ)| + |(b : ℝ)| := by
  refine (w472870 _ _).trans (add_le_add ?_ ?_) <;>
  · rw [C_mul_X_eq_monomial]
    exact w673925 _ _

theorem w292945 {d : ℕ} (a b c e : ℤ) {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    w859874 (w505077 a b c e F) ≤ ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) ^ d * w859874 F := by
  set M : ℝ := ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) with hM
  have w573381 : ∀ i, w859874 (w569179 a b c e i) ≤ M := by
    intro i
    fin_cases i
    · refine (w102030 a b).trans ?_
      rw [hM]
      push_cast
      exact le_max_left _ _
    · refine (w102030 c e).trans ?_
      rw [hM]
      push_cast
      exact le_max_right _ _
  have hsum : w505077 a b c e F =
      ∑ m ∈ F.support, aeval (w569179 a b c e) (monomial m (F.coeff m)) := by
    rw [w195305]
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine (w154911 _ _).trans ?_
  rw [w859874, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have w795580 : ∑ i ∈ m.support, m i = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp hm)
    have h2 : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    exact h2
  have w728137 : w859874 (m.prod fun i k => w569179 a b c e i ^ k) ≤ M ^ d := by
    rw [Finsupp.prod]
    refine (w598757 _ _).trans ?_
    refine (Finset.prod_le_prod₀ (fun i _ => w199718 _)
      (fun i _ => (w862348 _ _).trans (pow_le_pow_left₀ (w199718 _) (w573381 i) _))).trans (le_of_eq
          ?_)
    rw [Finset.prod_pow_eq_pow_sum, w795580]
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (w418231 _ _).trans ?_
  rw [mul_comm (M ^ d)]
  exact mul_le_mul_of_nonneg_left w728137 (abs_nonneg _)

end w403962.w926509
