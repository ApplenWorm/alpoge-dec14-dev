module
public import P.M61491
public import P.M31838

public section

noncomputable section

namespace w387988.w623502

open NumberField Module Real w351061 Height MvPolynomial Finset

attribute [local instance] Matrix.seminormedAddCommGroup

variable {K : Type} [Field K] [NumberField K]

private theorem v108721 (h2 : finrank ℚ K = 2) {e w : K}
    (w775088 : (∃ q : ℚ, e = algebraMap ℚ K q) → ∃ r : ℚ, w = algebraMap ℚ K r)
    (h0 : Algebra.trace ℚ K w = 0) (h1 : Algebra.trace ℚ K (e * w) = 0) : w = 0 := by
  by_cases he : ∃ q : ℚ, e = algebraMap ℚ K q
  · obtain ⟨r, rfl⟩ := w775088 he
    rw [Algebra.trace_algebraMap, h2] at h0
    simp_all
  simp only [not_exists] at he
  by_contra hw
  have hli : LinearIndependent ℚ ![1, e] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    by_cases ht : t = 0
    · subst ht
      simpa using hst
    refine absurd ?_ (he (-s / t))
    have ht' : algebraMap ℚ K t ≠ 0 := by simpa using ht
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
    rw [map_div₀, map_neg, eq_div_iff ht']
    linear_combination hst
  have hmem : w⁻¹ ∈ Submodule.span ℚ (Set.range ![1, e]) := by
    rw [hli.span_eq_top_of_card_eq_finrank' (by simp [h2])]
    exact Submodule.mem_top
  rw [Matrix.range_cons_cons_empty] at hmem
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hmem
  have w860464 : (1 : K) = s • w + t • (e * w) := by
    rw [← mul_inv_cancel₀ hw, ← hst, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      Algebra.smul_def]
    ring
  have := congrArg (Algebra.trace ℚ K) w860464
  rw [map_add, map_smul, map_smul, h0, h1, smul_zero, smul_zero, add_zero,
    ← map_one (algebraMap ℚ K), Algebra.trace_algebraMap, h2] at this
  norm_num at this

private theorem w438401 {y : K} (hy : IsIntegral ℤ y) :
    ∃ t : ℤ, (t : ℚ) = Algebra.trace ℚ K y := by
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) hy)
  exact ⟨t, by simpa using ht⟩

private theorem w987329 (h2 : finrank ℚ K = 2) {y : K} {t : ℤ} {B : ℝ}
    (ht : (t : ℚ) = Algebra.trace ℚ K y) (hB : ∀ φ : K →ₐ[ℚ] ℂ, ‖φ y‖ ≤ B) :
    |(t : ℝ)| ≤ 2 * B := by
  have hsum : (t : ℂ) = ∑ φ : K →ₐ[ℚ] ℂ, φ y := by
    rw [← trace_eq_sum_embeddings (E := ℂ), ← ht]
    simp
  rw [← Complex.norm_intCast, hsum]
  calc ‖∑ φ : K →ₐ[ℚ] ℂ, φ y‖ ≤ ∑ φ : K →ₐ[ℚ] ℂ, ‖φ y‖ := norm_sum_le _ _
    _ ≤ ∑ _φ : K →ₐ[ℚ] ℂ, B := sum_le_sum fun φ _ => hB φ
    _ = 2 * B := by rw [sum_const, card_univ, AlgHom.card, h2, nsmul_eq_mul]; norm_num

private theorem w767500 (σ : K ≃ₐ[ℚ] K) (φ : K →ₐ[ℚ] ℂ) {x : K} {D : ℕ}
    {X : ℝ} {a j k : ℕ} (hX : 1 ≤ X) (hD : (D : ℝ) ≤ X) (hx : house x ≤ X)
    (hjk : j + k ≤ 2 * a + 1) :
    ‖φ ((D : K) ^ (2 * a + 1) * x ^ j * σ x ^ k)‖ ≤ X ^ (4 * a + 2) := by
  have h1 : ‖φ x‖ ≤ X := (norm_embedding_le_house x (φ : K →+* ℂ)).trans hx
  have h2 : ‖φ (σ x)‖ ≤ X :=
    (norm_embedding_le_house x ((φ : K →+* ℂ).comp (σ : K →+* K))).trans hx
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow,
    norm_pow, norm_pow, Complex.norm_natCast]
  calc (D : ℝ) ^ (2 * a + 1) * ‖φ x‖ ^ j * ‖φ (σ x)‖ ^ k ≤ X ^ (2 * a + 1) * X ^ j * X ^ k := by
        gcongr
    _ = X ^ (2 * a + 1 + (j + k)) := by ring
    _ ≤ X ^ (4 * a + 2) := pow_le_pow_right₀ hX (by omega)

theorem w436757 : w990356 := by
  intro w361782 hph a M hM K _ _ σ e J h2 w513829 he
  rcases Nat.eq_zero_or_pos M with rfl | w646646
  · refine ⟨1, one_ne_zero, fun i => by simp, fun i => i.elim0, fun z => ?_⟩
    rw [map_one, w658758]
    exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (w552000 z) w513829)) (by positivity)
  have ha : 1 ≤ a := by nlinarith
  obtain ⟨X, w836095⟩ : ∃ X : ℝ, X = exp (2 * J) := ⟨_, rfl⟩
  have hX : 1 ≤ X := w836095 ▸ one_le_exp (by linarith)
  have hH : ∀ i, mulHeight₁ (e i) ≤ X := fun i => by
    rw [w048554, h2, w836095]
    exact exp_le_exp.2 (by push_cast; linarith [he i])
  choose D hD0 w906694 w348618 using fun i => (w361782 K (e i)).2
  have hex : ∀ (p : Fin M × Fin 2) (q : Fin (a + 1) × Fin (a + 1)), ∃ t : ℤ,
      (t : ℚ) = Algebra.trace ℚ K ((D p.1 : K) ^ (2 * a + 1) * e p.1 ^ ((q.1 : ℕ) + p.2) *
        σ (e p.1) ^ (q.2 : ℕ)) ∧ |(t : ℝ)| ≤ 2 * X ^ (4 * a + 2) := by
    rintro ⟨i, ε⟩ ⟨j, k⟩
    have hjk : (j : ℕ) + ε + k ≤ 2 * a + 1 := by omega
    have hint :
        IsIntegral ℤ ((D i : K) ^ (2 * a + 1) * e i ^ ((j : ℕ) + ε) * σ (e i) ^ (k : ℕ)) := by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hjk
      have hy : (D i : K) ^ (2 * a + 1) * e i ^ ((j : ℕ) + ε) * σ (e i) ^ (k : ℕ) =
          (D i : K) ^ r * ((D i : K) * e i) ^ ((j : ℕ) + ε) * σ ((D i : K) * e i) ^ (k : ℕ) := by
        rw [hr, map_mul, map_natCast]
        ring
      rw [hy]
      exact ((isIntegral_natCast (D i)).pow _ |>.mul ((w906694 i).pow _)).mul
        ((map_isIntegral_int σ (w906694 i)).pow _)
    obtain ⟨t, ht⟩ := w438401 hint
    exact ⟨t, ht, w987329 h2 ht fun φ => w767500 σ φ hX
      ((w348618 i).trans (hH i)) ((w361782 K (e i)).1.trans (hH i)) hjk⟩
  choose A w594998 w010422 using hex
  have hcard : Fintype.card (Fin M × Fin 2) < Fintype.card (Fin (a + 1) × Fin (a + 1)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨x, hx0, hAx, w984379⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le (Matrix.of A) hcard (by simp; omega)
  obtain ⟨L, w842274⟩ : ∃ L : ℝ, L = ((a : ℝ) + 1) ^ 2 * (2 * X ^ (4 * a + 2)) := ⟨_, rfl⟩
  have hB1 : 1 ≤ 2 * X ^ (4 * a + 2) := by nlinarith [one_le_pow₀ (n := 4 * a + 2) hX]
  have w831488 : 1 ≤ L := by
    rw [w842274]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(a.cast_nonneg : (0 : ℝ) ≤ a)]))
      hB1
  have hxL : ∀ q, |(x q : ℝ)| ≤ L := by
    intro q
    have hnorm : ‖Matrix.of A‖ ≤ 2 * X ^ (4 * a + 2) :=
      (Matrix.norm_le_iff (by positivity)).2 fun p q => by
        simpa [Int.norm_eq_abs] using w010422 p q
    have hbase : (1 : ℝ) ≤ Fintype.card (Fin (a + 1) × Fin (a + 1)) * max 1 ‖Matrix.of A‖ :=
      one_le_mul_of_one_le_of_one_le (by simp; nlinarith) (le_max_left _ _)
    have w354342 : (Fintype.card (Fin M × Fin 2) : ℝ) /
        (Fintype.card (Fin (a + 1) × Fin (a + 1)) - Fintype.card (Fin M × Fin 2)) ≤ 1 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hM' : ((4 * M : ℕ) : ℝ) ≤ ((a + 1) ^ 2 : ℕ) := by exact_mod_cast hM
      push_cast at hM' ⊢
      have hpos : (0 : ℝ) < M := by exact_mod_cast w646646
      rw [div_le_one (by nlinarith)]
      nlinarith
    calc |(x q : ℝ)| = ‖x q‖ := (Int.norm_eq_abs _).symm
      _ ≤ ‖x‖ := norm_le_pi_norm x q
      _ ≤ _ := w984379
      _ ≤ _ := rpow_le_rpow_of_exponent_le hbase w354342
      _ = Fintype.card (Fin (a + 1) × Fin (a + 1)) * max 1 ‖Matrix.of A‖ := rpow_one _
      _ ≤ L := by
        rw [w842274, Fintype.card_prod, Fintype.card_fin]
        push_cast
        rw [sq]
        gcongr
        exact max_le hB1 hnorm
  let mono : Fin (a + 1) × Fin (a + 1) → Fin 2 →₀ ℕ := fun q =>
    Finsupp.single 0 (q.1 : ℕ) + Finsupp.single 1 (q.2 : ℕ)
  have hmono : Function.Injective mono := by
    intro q q' h
    exact Prod.ext (Fin.ext (by simpa [mono] using DFunLike.congr_fun h 0))
      (Fin.ext (by simpa [mono] using DFunLike.congr_fun h 1))
  obtain ⟨P, w799076⟩ : ∃ P : MvPolynomial (Fin 2) ℤ, P = ∑ q, monomial (mono q) (x q) :=
    ⟨_, rfl⟩
  have hcoeff : ∀ q, P.coeff (mono q) = x q := by
    intro q
    rw [w799076, coeff_sum, Finset.sum_eq_single q
      (fun q' _ hq' => by simp [coeff_monomial, hmono.ne hq']) (by simp)]
    simp [coeff_monomial]
  have w449022 : ∀ μ, (∀ q, mono q ≠ μ) → P.coeff μ = 0 := by
    intro μ hμ
    simp [w799076, coeff_monomial, hμ]
  have hsupp : ∀ μ ∈ P.support, ∃ q, mono q = μ := by
    intro μ hμ
    by_contra h
    exact mem_support_iff.1 hμ (w449022 μ (by simpa using h))
  have hP0 : P ≠ 0 := by
    obtain ⟨q, hq⟩ := Function.ne_iff.1 hx0
    intro hP
    apply hq
    rw [← hcoeff q, hP]
    simp
  have w795580 : ∀ i, P.degreeOf i ≤ a := by
    intro i
    rw [degreeOf_le_iff]
    intro μ hμ
    obtain ⟨q, rfl⟩ := hsupp μ hμ
    fin_cases i
    · simpa [mono] using Nat.le_of_lt_succ q.1.isLt
    · simpa [mono] using Nat.le_of_lt_succ q.2.isLt
  have w543999 : ∀ μ, |(P.coeff μ : ℝ)| ≤ L := by
    intro μ
    by_cases h : ∃ q, mono q = μ
    · obtain ⟨q, rfl⟩ := h
      rw [hcoeff]
      exact hxL q
    · rw [w449022 μ (by simpa using h)]
      simpa using zero_le_one.trans w831488
  have heval : ∀ z w : K, aeval ![z, w] P = ∑ q, (x q : K) * z ^ (q.1 : ℕ) * w ^ (q.2 : ℕ) := by
    intro z w
    rw [w799076, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [mono, aeval_monomial, Finsupp.prod_add_index', pow_add]
    ring
  have w307406 : ∀ i, aeval ![e i, σ (e i)] P = 0 := by
    intro i
    have w592256 : ∀ ε : Fin 2, Algebra.trace ℚ K
        ((D i : K) ^ (2 * a + 1) * e i ^ (ε : ℕ) * aeval ![e i, σ (e i)] P) = 0 := by
      intro ε
      have h := congrArg (Int.cast : ℤ → ℚ) (congrFun hAx (i, ε))
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Int.cast_sum,
        Int.cast_mul, Int.cast_zero, w594998] at h
      rw [← h, heval, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_comm _ ((x q : ℤ) : ℚ), ← smul_eq_mul ((x q : ℤ) : ℚ), ← map_smul, Algebra.smul_def,
        map_intCast]
      congr 1
      ring
    have hw : (D i : K) ^ (2 * a + 1) * aeval ![e i, σ (e i)] P = 0 := by
      refine v108721 h2 ?_ (by simpa using w592256 0)
        (by simpa [mul_assoc, mul_left_comm] using w592256 1)
      rintro ⟨q0, w190203⟩
      refine ⟨(D i : ℚ) ^ (2 * a + 1) * ∑ q, (x q : ℚ) * q0 ^ (q.1 : ℕ) * q0 ^ (q.2 : ℕ), ?_⟩
      have hσ : σ (e i) = e i := by rw [w190203, AlgEquiv.commutes]
      rw [heval, hσ, w190203]
      simp
    exact (mul_eq_zero.1 hw).resolve_left (pow_ne_zero _ (by exact_mod_cast (hD0 i).ne'))
  refine ⟨P, hP0, w795580, w307406, fun z => ?_⟩
  have h := hph K P a L z (σ z) w831488 w795580 w543999
  rw [w852673] at h
  have w463900 : log (((a : ℝ) + 1) ^ 2 * L) = 4 * log ((a : ℝ) + 1) + log 2 + (8 * a + 4) * J := by
    have w982313 : X ^ (4 * a + 2) = exp (((4 * a + 2 : ℕ) : ℝ) * (2 * J)) := by
      rw [exp_nat_mul, w836095]
    rw [w842274, w982313, log_mul, log_mul, log_mul, log_pow, log_exp]
    · push_cast
      ring
    all_goals positivity
  have h1 := log_le_sub_one_of_pos (show (0 : ℝ) < a + 1 by positivity)
  have h2' := log_two_lt_d9
  have h3 := w552000 z
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  nlinarith [mul_nonneg (sub_nonneg.2 ha') w513829, mul_nonneg (by positivity : (0 : ℝ) ≤ a) h3]

end w387988.w623502
