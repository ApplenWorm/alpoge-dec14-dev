import P.M31156
import P.M80791
import P.M96017
import P.M36846

noncomputable section
namespace w403962.w897473
open MvPolynomial

section Helpers
variable {K : Type} [Field K]

private theorem w322396 (Δ : MvPolynomial (Fin 2) K) :
    v545052 K (rename ![(0 : Fin 3), 2] Δ) =
      rename (fun i => (![(0 : Fin 3), 2] i, (0 : Fin 2))) Δ := by
  change rename (fun j => (j, (0 : Fin 2))) (rename ![(0 : Fin 3), 2] Δ) = _
  rw [rename_rename]
  rfl

private theorem w292302 (p : ℕ) (Δ : MvPolynomial (Fin 2) K) :
    w388448 p K (v545052 K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  classical
  refine derivation_eq_zero_of_forall_mem_vars fun v w573381 => ?_
  rw [w322396] at w573381
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ w573381)
  fin_cases i <;> simp [w147091, pderiv_X]

private theorem w802683 (a p : ℕ) {Δ : MvPolynomial (Fin 2) K}
    {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (v545052 K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (w804696 a p) δ := by
  classical
  rw [w322396]
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← hΔ hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun v c => c • w804696 a p v)
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun i _ => ?_
  fin_cases i <;> simp [w804696, w814969]

end Helpers

private theorem w182903 (p a M : ℕ) (ha : 1 ≤ a) :
    p * (w687239 a (M + 1) + 1) ≤
      (w218196 p a (M + 1) + w845526 p (M + 1)) *
        w127343 a (M + 1) := by
  have hk : p ≤ 4 * (M + 1) * w845526 p (M + 1) := by
    have h := Nat.lt_div_mul_add (a := p + 4 * (M + 1) - 1) (show 0 < 4 * (M + 1) by omega)
    rw [w845526]
    generalize (p + 4 * (M + 1) - 1) / (4 * (M + 1)) = q at h ⊢
    generalize hs : q * (4 * (M + 1)) = s at h
    rw [mul_comm, hs]
    omega
  simp only [w687239, w218196, w127343, Nat.add_sub_cancel]
  nlinarith [Nat.mul_le_mul_right (2 * a * (M + 1)) hk]

theorem w989474 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N δ : ℕ}
    {w579066 w247127 Q : w292256 K} {Δ : MvPolynomial (Fin 2) K} (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hg : w388448 p K w579066 ≠ 0) (hw1 : w388448 p K w247127 = -(w579066 ^ (p - 1) * w388448 p K w579066))
    (w731111 : (w388448 p K w579066).IsWeightedHomogeneous (w804696 a p) (a * (N - 1)))
    (w474007 : w579066.IsWeightedHomogeneous (w804696 a p) (a * N))
    (w663607 : w247127.IsWeightedHomogeneous (w804696 a p) (p * (a * N)))
    (hQ : Q.IsWeightedHomogeneous (w804696 a p) (w218196 p a N))
    (hΔ : Δ.IsHomogeneous δ)
    (hmem : v545052 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (w218196 p a N + w845526 p N), w579066,
        w247127}) :
    ∃ P A w465394 w926895 : w292256 K, P.IsWeightedHomogeneous (w804696 a p) (p
      * w687239 a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ w579066 = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (w388448 p K w579066) ^ (2 * p) *
          MvPolynomial.eval ξ Q ^ w127343 a N) ∧
      v545052 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * w127343 a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (w687239 a N + 1)) + w465394 * w579066 ^ p + w926895 * w247127 ∧
      A.IsWeightedHomogeneous (w804696 a p)
        (p * (w127343 a N * δ + w687239 a N) - p * (w687239 a N + 1)) ∧
      w465394.IsWeightedHomogeneous (w804696 a p)
        (p * (w127343 a N * δ + w687239 a N) - p * (a * N)) ∧
      w926895.IsWeightedHomogeneous (w804696 a p)
        (p * (w127343 a N * δ + w687239 a N) - p * (a * N)) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hL : w388448 p K (v545052 K (rename ![(0 : Fin 3), 2] Δ) ^
      (p * w127343 a (M + 1))) = 0 := by
    rw [Derivation.leibniz_pow, w292302, smul_zero, smul_zero]
  have hX : ∀ k, w388448 p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    simp [Derivation.leibniz_pow, w147091, pderiv_X]
  have w106157 : (w514587 p (w388448 p K) (w388448 p K w579066) w579066
      (Q ^ w127343 a (M + 1))).IsWeightedHomogeneous (w804696 a p)
        (p * w687239 a (M + 1)) := by
    have w492100 : w579066.IsWeightedHomogeneous (fun v => (w804696 a p v : ℤ))
        (((a * (M + 1 - 1) : ℕ) : ℤ) + a) := by
      convert (w877881 _ _ _).2 w474007 using 1
      push_cast [Nat.add_sub_cancel]
      ring
    have h := w453537 hp a ((w877881 _ _ _).2 w731111)
      w492100 ((w877881 _ _ _).2 (hQ.pow (w127343 a (M + 1))))
    rw [← w877881]
    convert h using 1
    simp only [w687239, w218196, smul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  have w000881 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ w579066 = 0 →
      eval ξ (w514587 p (w388448 p K) (w388448 p K w579066) w579066 (Q ^ w127343 a (M + 1))) =
        eval ξ (w388448 p K w579066) ^ (2 * p) * eval ξ Q ^ w127343 a (M + 1) := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1
      (w962530 (w388448 p K) p (w388448 p K w579066) w579066 (Q ^ w127343 a (M + 1)))
    have h := congrArg (eval ξ) hr
    simp only [map_mul, map_sub, map_pow, hξ, mul_zero] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, w327511⟩ := Ideal.mem_span_insert.1 hmem
  have hdiff : (v545052 K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ w127343 a (M + 1) -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (w218196 p a (M + 1) +
        w845526 p (M + 1))) ^ w127343 a (M + 1) ∈ Ideal.span {w579066, w247127} :=
    Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) (by rwa [w327511, add_sub_cancel_left])
  obtain ⟨w465394, w926895, hE⟩ := Ideal.mem_span_pair.1 hdiff
  have w036682 : v545052 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * w127343 a (M + 1)) *
      w514587 p (w388448 p K) (w388448 p K w579066) w579066 (Q ^ w127343 a (M + 1)) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((w218196 p a (M + 1) +
        w845526 p (M + 1)) * w127343 a (M + 1)) *
          w514587 p (w388448 p K) (w388448 p K w579066) w579066 (α ^ w127343 a (M + 1)) +
        (w514587 p (w388448 p K) (w388448 p K w579066) w579066 (w579066 * w465394) +
          w514587 p (w388448 p K) (w388448 p K w579066) w579066 (w247127 * w926895)) := by
    rw [← w499391 _ _ _ _ hL, ← w499391 _ _ _ _ (hX _),
      ← w499844, ← w499844]
    congr 1
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    linear_combination -hE
  set I := Ideal.span (Set.range
    ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (w687239 a (M + 1) + 1)), w579066 ^ p, w247127])
  have h0 : X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (w687239 a (M + 1) + 1)) ∈ I :=
    Ideal.subset_span ⟨0, rfl⟩
  have h1 : Ideal.span {w579066 ^ p, w247127} ≤ I :=
    Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨Ideal.subset_span ⟨1, rfl⟩,
      Set.singleton_subset_iff.2 (Ideal.subset_span ⟨2, rfl⟩)⟩)
  have w703215 : v545052 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * w127343 a (M + 1)) *
      w514587 p (w388448 p K) (w388448 p K w579066) w579066 (Q ^ w127343 a (M + 1)) ∈ I := by
    rw [w036682]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow _
      (w182903 p a M ha)) h0)) (add_mem ?_ (h1 ?_))
    · exact h1 (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
        (w182243 _ p _ w579066 w465394 rfl))
    · exact w613378 _ p _ w579066 w247127 w926895 hw1
  have w480907 : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (w687239 a (M + 1) + 1)),
      w579066 ^ p, w247127] i).IsWeightedHomogeneous (w804696 a p)
        (![p * (w687239 a (M + 1) + 1), p * (a * (M + 1)), p * (a * (M + 1))] i) := by
    intro i
    fin_cases i
    · simpa [w804696, w814969] using
        (isWeightedHomogeneous_X K (w804696 a p) ((0 : Fin 3), (0 : Fin 2))).pow
          (p * (w687239 a (M + 1) + 1))
    · simpa using w474007.pow p
    · exact w663607
  have hLP := ((w802683 a p hΔ).pow
    (p * w127343 a (M + 1))).mul w106157
  rw [smul_eq_mul, mul_assoc, ← mul_add] at hLP
  obtain ⟨c, hc, w351557⟩ := w644376 _ _ _ w480907 hLP w703215
  refine ⟨_, c 0, c 1, c 2, w106157, w000881, ?_, (w351557 0).1, (w351557 1).1, (w351557 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end w403962.w897473
