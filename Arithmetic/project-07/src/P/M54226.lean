module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
namespace w300425
open MvPolynomial

def w040228 (a : ℝ) : w260135 :=
  X 0 ^ 2 + C ((minpoly ℚ a).coeff 1) * X 0 * X 1 + C ((minpoly ℚ a).coeff 0) * X 1 ^ 2

theorem w968314 (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

theorem w263710 (m n : Fin 2 →₀ ℕ) (h : m 0 + m 1 = n 0 + n 1) (h0 : m 0 = n 0) :
    m = n := by
  ext i
  fin_cases i
  · exact h0
  · simp only [Fin.mk_one, Fin.isValue]
    omega

theorem w292067 (m : Fin 2 →₀ ℕ) (k : ℕ) (h : wt 1 m = 2 * k) : m 0 + m 1 = 2 * k := by
  simp only [wt, mul_one] at h
  exact_mod_cast h

theorem w222745 (m : Fin 2 →₀ ℕ) (k : ℕ) (h : wt 1 m ≤ 2 * k) : m 0 + m 1 ≤ 2 * k := by
  simp only [wt, mul_one] at h
  exact_mod_cast h

def w754557 : w260135 →ₐ[ℚ] Polynomial ℚ := aeval ![Polynomial.X, 1]

theorem w377135 (m : Fin 2 →₀ ℕ) (r : ℚ) :
    w754557 (monomial m r) = Polynomial.monomial (m 0) r := by
  rw [w754557, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [Polynomial.C_mul_X_pow_eq_monomial]

theorem w176238 (S : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → ℚ) (d : ℕ)
    (hS : ∀ n ∈ S, n 0 + n 1 = d) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = d) :
    (∑ n ∈ S, Polynomial.monomial (n 0) (g n)).coeff (m 0) = if m ∈ S then g m else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with w351207
  · rw [Finset.sum_eq_single_of_mem m w351207]
    · simp
    · intro n hn w713276
      split_ifs with h0
      · exact absurd (w263710 n m (by rw [hS n hn, hm]) h0) w713276
      · rfl
  · refine Finset.sum_eq_zero fun n hn => ?_
    split_ifs with h0
    · exact absurd (w263710 n m (by rw [hS n hn, hm]) h0 ▸ hn) w351207
    · rfl

theorem w840077 (G : w260135) (d : ℕ) (hG : G.IsHomogeneous d) (m : Fin 2 →₀ ℕ)
    (hm : m 0 + m 1 = d) : (w754557 G).coeff (m 0) = G.coeff m := by
  conv_lhs => rw [G.as_sum, map_sum]
  simp only [w377135]
  rw [w176238 G.support (fun n => G.coeff n) d _ m hm]
  · split_ifs with h
    · rfl
    · exact (notMem_support_iff.mp h).symm
  · intro n hn
    have := hG.degree_eq_sum_deg_support hn
    rw [← Finsupp.degree_apply, w968314] at this
    omega

theorem w966853 (f : w260135) (k : ℕ) (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = 2 * k) :
    (v859438 f 1 (2 * k)).coeff (m 0) = f.coeff m := by
  unfold v859438
  rw [w176238 _ _ (2 * k) (fun n hn => w292067 n k (Finset.mem_filter.mp hn).2)
    m hm]
  split_ifs with h
  · rfl
  · by_contra w713276
    apply h
    refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr (Ne.symm w713276), ?_⟩
    simp only [wt, mul_one]
    exact_mod_cast hm

theorem w797934 (f : w260135) (k : ℕ) : (v859438 f 1 (2 * k)).natDegree ≤ 2 * k := by
  unfold v859438
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
  have := w292067 n k (Finset.mem_filter.mp hn).2
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

theorem w100189 (a : ℝ) (ha : (minpoly ℚ a).natDegree = 2) (i : ℕ) :
    ∀ Q : Polynomial ℚ, Q ≠ 0 → i ≤ (Q.map (algebraMap ℚ ℝ)).rootMultiplicity a →
      minpoly ℚ a ^ i ∣ Q := by
  have hint : IsIntegral ℚ a := minpoly.ne_zero_iff.mp (by intro h; simp [h] at ha)
  induction i with
  | zero => intro Q _ _; simp
  | succ i ih =>
    intro Q hQ hi
    have w432456 : Polynomial.aeval a Q = 0 := by
      have hpos : 0 < (Q.map (algebraMap ℚ ℝ)).rootMultiplicity a := by omega
      rw [Polynomial.rootMultiplicity_pos (Polynomial.map_ne_zero hQ)] at hpos
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hpos
    obtain ⟨Q', rfl⟩ := minpoly.dvd ℚ a w432456
    have hQ' : Q' ≠ 0 := right_ne_zero_of_mul hQ
    have hsep : ((minpoly ℚ a).map (algebraMap ℚ ℝ)).Separable :=
      (minpoly.irreducible hint).separable.map
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable hsep a
    rw [Polynomial.map_mul, Polynomial.rootMultiplicity_mul
      (by rw [← Polynomial.map_mul]; exact Polynomial.map_ne_zero hQ)] at hi
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih Q' hQ' (by omega))

theorem w403995 (E : Polynomial ℚ) (a : ℝ) (k : ℕ)
    (ha : (minpoly ℚ a).natDegree = 2) (hE : E ≠ 0) (w795580 : E.natDegree ≤ 2 * k)
    (hm : (E.map (algebraMap ℚ ℝ)).rootMultiplicity a = k) :
    ∃ c : ℚ, c ≠ 0 ∧ E = Polynomial.C c * minpoly ℚ a ^ k := by
  obtain ⟨Q, rfl⟩ := w100189 a ha k E hE hm.ge
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hE
  have hp : minpoly ℚ a ^ k ≠ 0 := left_ne_zero_of_mul hE
  rw [Polynomial.natDegree_mul hp hQ, Polynomial.natDegree_pow, ha] at w795580
  have h0 : Q.natDegree = 0 := by omega
  refine ⟨Q.coeff 0, ?_, ?_⟩
  · intro h
    apply hQ
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero]
  · rw [mul_comm, ← Polynomial.eq_C_of_natDegree_eq_zero h0]

theorem w010218 (a : ℝ) (ha : (minpoly ℚ a).natDegree = 2) :
    w754557 (w040228 a) = minpoly ℚ a := by
  have hint : IsIntegral ℚ a := minpoly.ne_zero_iff.mp (by intro h; simp [h] at ha)
  have w295639 : (minpoly ℚ a).Monic := minpoly.monic hint
  conv_rhs => rw [w295639.as_sum, ha]
  simp [w040228, w754557, Finset.sum_range_succ]
  ring

theorem w991400 (a : ℝ) : (w040228 a).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow _ _).add ((isHomogeneous_C_mul_X _ _).mul (isHomogeneous_X _ _))).add
    (isHomogeneous_C_mul_X_pow _ _ _)

theorem w173877 (f : w260135) (k : ℕ) (a : ℝ) (hk : 1 ≤ k) (htop : v256876 f 1 (2 * k))
    (ha : (minpoly ℚ a).natDegree = 2) (hm : v490912 f 1 (2 * k) a = k) :
    ∃ (c : ℚ) (R : w260135), c ≠ 0 ∧ R.totalDegree < 2 * k ∧ f = C c * w040228 a ^ k + R := by
  have w076856 : v859438 f 1 (2 * k) ≠ 0 := by
    obtain ⟨m, hm, hw⟩ := htop.2
    intro h
    have := w966853 f k m (w292067 m k hw)
    rw [h, Polynomial.coeff_zero] at this
    exact (mem_support_iff.mp hm) this.symm
  obtain ⟨c, hc, w131366⟩ := w403995 _ a k ha w076856 (w797934 f k) hm
  refine ⟨c, f - C c * w040228 a ^ k, hc, ?_, by ring⟩
  have hF : (C c * w040228 a ^ k : w260135).IsHomogeneous (2 * k) :=
    ((w991400 a).pow k).C_mul c
  have w418463 : w754557 (C c * w040228 a ^ k) = v859438 f 1 (2 * k) := by
    rw [map_mul, map_pow, w010218 a ha, w131366]
    simp [w754557]
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, (f - C c * w040228 a ^ k).coeff m ≠ 0 → m 0 + m 1 < 2 * k := by
    intro m hm'
    rw [coeff_sub] at hm'
    by_contra hlt
    rcases (not_lt.mp hlt).lt_or_eq with hgt | heq
    · apply hm'
      have h1 : f.coeff m = 0 := by
        by_contra h
        have := w222745 m k (htop.1 m (mem_support_iff.mpr h))
        omega
      have h2 : (C c * w040228 a ^ k : w260135).coeff m = 0 :=
        hF.coeff_eq_zero (by rw [w968314]; omega)
      rw [h1, h2, sub_zero]
    · apply hm'
      rw [← w840077 _ (2 * k) hF m heq.symm, w418463, w966853 f k m heq.symm, sub_self]
  rw [totalDegree, Finset.sup_lt_iff (by rw [bot_eq_zero]; omega)]
  intro m hm'
  have := hcoeff m (mem_support_iff.mp hm')
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

end w300425
end w439130.v648205.w626428
