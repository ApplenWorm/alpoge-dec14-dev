module
public import P.M25486

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {d : ℕ}

private lemma w019708 (r : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : w588340 r s y = Polynomial.eval₂ (MvPolynomial.eval s) y r := by
  unfold w588340
  rw [Polynomial.eval_map]

private lemma w612528 (r : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => w588340 r p.1 p.2 := by
  have h : ∀ p : (Fin d → ℂ) × ℂ, w588340 r p.1 p.2 =
      ∑ i ∈ Finset.range (r.natDegree + 1), eval p.1 (r.coeff i) * p.2 ^ i := by
    intro p
    rw [w019708, Polynomial.eval₂_eq_sum_range]
  simp_rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma w351683 {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (x : ι → ℂ)
    (R : MvPolynomial (Fin d) ℂ) : eval x (aeval t R) = eval (fun j => eval x (t j)) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, aeval_X, eval_X]

private lemma w472701 {ι : Type} (t : Fin d → MvPolynomial ι ℂ) (l : MvPolynomial ι ℂ)
    (x : ι → ℂ) (A : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (Polynomial.eval₂ (aeval t).toRingHom l A) =
      w588340 A (fun j => eval x (t j)) (eval x l) := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq, w019708]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, w019708, map_mul, map_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w351683]

private def w042448 {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ) :
    Polynomial (MvPolynomial (Fin d) ℂ) :=
  ∑ m ∈ r.support, Polynomial.C (MvPolynomial.C (r.coeff m) * D ^ (N - ∑ i, m i)) *
    ∏ i, G i ^ m i

private lemma w078046 {ι : Type} [Fintype ι] (D : MvPolynomial (Fin d) ℂ)
    (G : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : ℕ) (r : MvPolynomial ι ℂ)
    (hr : r.totalDegree ≤ N) (s : Fin d → ℂ) (y : ℂ) (hD : eval s D ≠ 0) :
    w588340 (w042448 D G N r) s y =
      eval s D ^ N * eval (fun i => w588340 (G i) s y / eval s D) r := by
  rw [w019708, MvPolynomial.eval_eq' _ r, Finset.mul_sum]
  simp only [w042448, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_finsetProd, Polynomial.eval₂_pow, ← w019708]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 : (∑ i, m i) ≤ N := by
    have := (le_totalDegree hm).trans hr
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le w795580
  rw [hj, Nat.add_sub_cancel_left]
  simp only [map_mul, MvPolynomial.eval_C, map_pow, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, pow_add]
  field_simp

theorem w697893 : w365331 := by
  intro hcov ι _ P h d 𝒢 hP hpres q w hq w432456 hcont
  obtain ⟨w115941, hFi, hD0, hind, -, w164261, hnum, hsurj, hsep⟩ := hpres
  set w178212 : (Fin d → ℂ) × ℂ → ι → ℂ :=
    fun p i => w588340 (𝒢.w136368 i) p.1 p.2 / eval p.1 𝒢.w739387 with w699858
  have hlift : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.w739387 ≠ 0 → w588340 𝒢.eqn p.1 p.2 = 0 →
      w178212 p ∈ zeroLocus ℂ P ∧ 𝒢.v812463 (w178212 p) = p.1 := by
    intro p hD hF
    obtain ⟨x, hx, hxs, hxy⟩ := hsurj p.1 p.2 hD hF
    have hxe : w178212 p = x := by
      funext i
      have := (hnum x hx (by rw [hxs]; exact hD)).2 i
      rw [hxs, hxy] at this
      simp only [w699858]
      rw [← this]
      field_simp
    exact hxe ▸ ⟨hx, hxs⟩
  have w266882 : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 →
      w178212 (𝒢.v812463 x, eval x 𝒢.sep) = x := by
    intro x hx hD
    funext i
    simp only [w699858]
    rw [← (hnum x hx hD).2 i]
    field_simp
  have hmaps : Set.MapsTo w178212 {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.w739387 ≠ 0 ∧
      w588340 𝒢.eqn p.1 p.2 = 0} {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0} :=
    fun p hp => by
      obtain ⟨h1, h2⟩ := hlift p hp.1 hp.2
      exact ⟨h1, by rw [h2]; exact hp.1⟩
  have w806332 : ContinuousOn w178212 {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.w739387 ≠ 0 ∧
      w588340 𝒢.eqn p.1 p.2 = 0} := by
    refine continuousOn_pi.2 fun i => ?_
    exact (w612528 _).continuousOn.div
      ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1
  set n := q.natDegree
  set N := (Finset.range n).sup fun k => (q.coeff k).totalDegree
  set a : ℕ → Polynomial (MvPolynomial (Fin d) ℂ) := fun k =>
    Polynomial.C 𝒢.w739387 ^ (N * (n - 1 - k)) * w042448 𝒢.w739387 𝒢.w136368 N (q.coeff k) with ha
  set Q : Polynomial (Polynomial (MvPolynomial (Fin d) ℂ)) :=
    Polynomial.X ^ n + ∑ k ∈ Finset.range n, Polynomial.C (a k) * Polynomial.X ^ k with hQ
  have w544475 : Q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k hk => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
      (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hk))
  set v : (Fin d → ℂ) × ℂ → ℂ := fun p => eval p.1 𝒢.w739387 ^ N * w (w178212 p) with w573381
  have w993267 : ContinuousOn v {p : (Fin d → ℂ) × ℂ | eval p.1 𝒢.w739387 ≠ 0 ∧
      w588340 𝒢.eqn p.1 p.2 = 0} :=
    (((MvPolynomial.continuous_eval _).comp continuous_fst).pow N).continuousOn.mul
      (hcont.comp w806332 hmaps)
  have w513898 : ∀ p : (Fin d → ℂ) × ℂ, eval p.1 𝒢.w739387 ≠ 0 → w588340 𝒢.eqn p.1 p.2 = 0 →
      (Q.map (Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2)).eval (v p) = 0 := by
    intro p hD hF
    have hr := w432456 (w178212 p) (hmaps ⟨hD, hF⟩).1 (hmaps ⟨hD, hF⟩).2
    rw [hq.as_sum] at hr
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C] at hr
    simp only [hQ, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have w220495 : ∀ k ∈ Finset.range n,
        Polynomial.eval₂RingHom (MvPolynomial.eval p.1) p.2 (a k) * v p ^ k =
          eval p.1 𝒢.w739387 ^ (N * n) * (eval (w178212 p) (q.coeff k) * w (w178212 p) ^ k) := by
      intro k hk
      have w999132 := Finset.mem_range.1 hk
      have w695094 : (q.coeff k).totalDegree ≤ N :=
        Finset.le_sup (f := fun k => (q.coeff k).totalDegree) hk
      simp only [ha, w573381, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        ← w019708]
      rw [w078046 _ _ _ _ w695094 _ _ hD]
      have w354342 : N * n = N * (n - 1 - k) + N + N * k := by
        have : n = (n - 1 - k) + 1 + k := by omega
        conv_lhs => rw [this]
        ring
      rw [w354342, pow_add, pow_add, mul_pow, ← pow_mul]
      simp only [w699858]
      ring
    rw [Finset.sum_congr rfl w220495, ← Finset.mul_sum]
    have hlead : v p ^ n = eval p.1 𝒢.w739387 ^ (N * n) * w (w178212 p) ^ n := by
      simp only [w573381, mul_pow, ← pow_mul]
    rw [hlead, ← mul_add]
    exact mul_eq_zero_of_right _ hr
  obtain ⟨B, A, hB, hBA⟩ := hcov d 𝒢.eqn 𝒢.w739387 w115941 hFi hD0 hsep Q v w544475 w513898 w993267
  refine ⟨Polynomial.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep A, aeval 𝒢.coord (B * 𝒢.w739387 ^ N),
    hind _ (mul_ne_zero hB (pow_ne_zero _ hD0)), fun x hx hD => ?_⟩
  have hF : w588340 𝒢.eqn (𝒢.v812463 x) (eval x 𝒢.sep) = 0 := w164261 x hx
  have := hBA (𝒢.v812463 x, eval x 𝒢.sep) hD hF
  simp only [w573381, w266882 x hx hD] at this
  rw [w351683, w472701, map_mul, map_pow]
  change eval (𝒢.v812463 x) B * eval (𝒢.v812463 x) 𝒢.w739387 ^ N * w x = _
  rw [mul_assoc, this]
  rfl

end w439130.w611278
