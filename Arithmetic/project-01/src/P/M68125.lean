import P.M47438

noncomputable section
namespace w439130.D
open MvPolynomial

section Rename
variable {K : Type} [CommRing K] {σ τ : Type}

theorem w110787 (D : Derivation K (MvPolynomial τ K) (MvPolynomial τ K)) (f : σ → τ)
    (h : ∀ i, D (X (f i)) = 0) (φ : MvPolynomial σ K) : D (rename f φ) = 0 := by
  induction φ using MvPolynomial.induction_on
  · rename_i c
    rw [rename_C]
    exact MvPolynomial.derivation_C D c
  · rename_i hφ hψ
    rw [map_add, map_add, hφ, hψ, add_zero]
  · rename_i φ i hφ
    rw [map_mul, rename_X, Derivation.leibniz, hφ, h, smul_zero, smul_zero, add_zero]

theorem w034306 (w : σ → ℕ) (w' : τ → ℕ) (f : σ → τ) (hw : ∀ i, w' (f i) = w i) (d : σ →₀ ℕ) :
    Finsupp.weight w' (d.mapDomain f) = Finsupp.weight w d := by
  refine Finsupp.induction_linear d ?_ ?_ ?_
  · simp
  · intro d e hd he
    rw [Finsupp.mapDomain_add, map_add, map_add, hd, he]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single, hw]

theorem v340806.w383885 {w : σ → ℕ} {w' : τ → ℕ} (f : σ → τ) (hw : ∀ i, w' (f i) = w i)
    {φ : MvPolynomial σ K} {m : ℕ} (hφ : φ.IsWeightedHomogeneous w m) :
    (rename f φ).IsWeightedHomogeneous w' m := by
  classical
  rw [φ.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [rename_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [w034306 w w' f hw, hφ (mem_support_iff.1 hd)]

end Rename

section w101995
variable (p : ℕ) (K : Type) [Field K]

theorem w732885 (j : Fin 3) (hj : j ≠ 1) : w519127 p K (X (j, 0)) = 0 := by
  classical
  simp [w519127, pderiv_X, hj]

theorem w263822 (Δ : MvPolynomial (Fin 2) K) :
    w519127 p K (w330585 K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  have : w330585 K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [w330585, rename_rename]
    rfl
  rw [this]
  refine w110787 _ _ (fun i => ?_) Δ
  fin_cases i
  · exact w732885 p K 0 (by decide)
  · exact w732885 p K 2 (by decide)

theorem w405623 (k : ℕ) : w519127 p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := by
  rw [Derivation.leibniz_pow, w732885 p K 0 (by decide), smul_zero, smul_zero]

theorem w245451 (a : ℕ) {Δ : MvPolynomial (Fin 2) K} {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (w330585 K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (w231367 a p) δ := by
  have : w330585 K (rename ![(0 : Fin 3), 2] Δ) = rename (fun i => ((![(0 : Fin 3), 2] i), (0 : Fin 2))) Δ := by
    simp only [w330585, rename_rename]
    rfl
  rw [this]
  refine v340806.w383885 _ (fun i => ?_) hΔ
  fin_cases i <;> simp [w231367, w850106]

end w101995

section Arithmetic

theorem w202584 (p N : ℕ) (hN : 1 ≤ N) : p ≤ 4 * N * w456038 p N := by
  unfold w456038
  have hpos : 0 < 4 * N := by omega
  have h1 := Nat.div_add_mod (p + 4 * N - 1) (4 * N)
  have h2 := Nat.mod_lt (p + 4 * N - 1) hpos
  generalize 4 * N * ((p + 4 * N - 1) / (4 * N)) = s at h1 ⊢
  generalize (p + 4 * N - 1) % (4 * N) = r at h1 h2
  omega

theorem w586952 (p a N : ℕ) (ha : 1 ≤ a) (hN : 1 ≤ N) :
    p * (v989661 a N + 1) ≤ (w601201 p a N + w456038 p N) * w355979 a N := by
  have hk := w202584 p N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize w456038 p (M + 1) = k at hk ⊢
  simp only [v989661, w601201, w355979, Nat.add_sub_cancel]
  have h2 : p * (2 * a * M + 1) ≤ k * (8 * a * (M + 1) ^ 2) := by
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (4 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = k * (8 * a * (M + 1) ^ 2) := by ring
  nlinarith [h2]

theorem w312088 (p a N : ℕ) (hN : 1 ≤ N) :
    w355979 a N * w601201 p a N + 2 * p * (a * (N - 1)) = p * v989661 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [v989661, w601201, Nat.add_sub_cancel]
  ring

end Arithmetic

theorem w739522 {R σ : Type} [CommRing R] (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    φ.IsWeightedHomogeneous (fun i => (w i : ℤ)) (n : ℤ) ↔ φ.IsWeightedHomogeneous w n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun i => (w i : ℤ)) d = (Finsupp.weight w d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

theorem w314397 {R σ : Type} [CommRing R] {w : σ → ℕ} {φ : MvPolynomial σ R} {m : ℕ}
    (hφ : φ.IsWeightedHomogeneous w m) (n : ℕ) : (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  simpa [smul_eq_mul] using hφ.pow n

theorem w996953 : w208639 := by
  intro p _ K _ _ a N δ w579066 w247127 Q Δ w754179 w830030 w206190 ha hN hg hw1 w731111 hw0 w663607 hQ hΔ hmem
  obtain ⟨w745081, w081924, hdiff, w547959⟩ := w754179 p K (w101995 K) (w519127 p K) (w519127 p K w579066) w579066 w247127 hg rfl hw1
  have w106157 : (proj p (w519127 p K) (w519127 p K w579066) w579066 (Q ^ w355979 a N)).IsWeightedHomogeneous (w231367 a p) (p * v989661 a N) := by
    have w492100 : w579066.IsWeightedHomogeneous (w231367 a p) (a * (N - 1) + a) := by
      have e : a * (N - 1) + a = a * N := by
        obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        ring
      rw [e]
      exact hw0
    have w455624 := (w739522 (w231367 a p) _ _).2 w731111
    have w155868 := (w739522 (w231367 a p) _ _).2 w492100
    rw [Nat.cast_add] at w155868
    have w692474 := (w739522 (w231367 a p) _ _).2 (w314397 hQ (w355979 a N))
    have h := w830030 p K a _ _ _ w579066 _ w455624 w155868 w692474
    have e : ((w355979 a N * w601201 p a N : ℕ) : ℤ) + 2 * p * ((a * (N - 1) : ℕ) : ℤ) = ((p * v989661 a N : ℕ) : ℤ) := by
      rw [← w312088 p a N hN]
      push_cast
      ring
    rw [e] at h
    exact (w739522 (w231367 a p) _ _).1 h
  have w000881 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ w579066 = 0 →
      eval ξ (proj p (w519127 p K) (w519127 p K w579066) w579066 (Q ^ w355979 a N)) =
        eval ξ (w519127 p K w579066) ^ (2 * p) * eval ξ Q ^ w355979 a N := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ w355979 a N))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, w327511⟩ := Ideal.mem_span_insert.1 hmem
  have w538115 : (w330585 K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ w355979 a N -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (w601201 p a N + w456038 p N)) ^ w355979 a N ∈ Ideal.span {w579066, w247127} := by
    rw [← Ideal.Quotient.eq, w327511]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', w711157⟩ := Ideal.mem_span_pair.1 w538115
  have hc : w519127 p K (w330585 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * w355979 a N)) = 0 := by
    rw [Derivation.leibniz_pow, w263822, smul_zero, smul_zero]
  have w036682 : w330585 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * w355979 a N) * proj p (w519127 p K) (w519127 p K w579066) w579066 (Q ^ w355979 a N) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((w601201 p a N + w456038 p N) * w355979 a N) * proj p (w519127 p K) (w519127 p K w579066) w579066 (α ^ w355979 a N) +
        (proj p (w519127 p K) (w519127 p K w579066) w579066 (w579066 * E) + proj p (w519127 p K) (w519127 p K w579066) w579066 (w247127 * E')) := by
    rw [← w745081 _ _ hc]
    have e : w330585 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * w355979 a N) * Q ^ w355979 a N =
        X ((0 : Fin 3), (0 : Fin 2)) ^ ((w601201 p a N + w456038 p N) * w355979 a N) * α ^ w355979 a N + (w579066 * E + w247127 * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -w711157
    rw [e, w081924, w081924, w745081 _ _ (w405623 p K _)]
  have hle := w586952 p a N ha hN
  have w703215 : w330585 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * w355979 a N) * proj p (w519127 p K) (w519127 p K w579066) w579066 (Q ^ w355979 a N) ∈
      Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (v989661 a N + 1)), w579066 ^ p, w247127]) := by
    have hsub : Ideal.span {w579066 ^ p, w247127} ≤
        Ideal.span (Set.range ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (v989661 a N + 1)), w579066 ^ p, w247127]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [w036682]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (w547959 E).1) (hsub (w547959 E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have w480907 : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (v989661 a N + 1)), w579066 ^ p, w247127] i).IsWeightedHomogeneous (w231367 a p)
      (![p * (v989661 a N + 1), p * (a * N), p * (a * N)] i) := by
    intro i
    fin_cases i
    · have h := w314397 (isWeightedHomogeneous_X K (w231367 a p) ((0 : Fin 3), (0 : Fin 2)))
        (p * (v989661 a N + 1))
      simpa [w231367, w850106] using h
    · exact w314397 hw0 p
    · exact w663607
  have hPe : (w330585 K (rename ![(0 : Fin 3), 2] Δ) ^ (p * w355979 a N) * proj p (w519127 p K) (w519127 p K w579066) w579066 (Q ^ w355979 a N)).IsWeightedHomogeneous
      (w231367 a p) (p * (w355979 a N * δ + v989661 a N)) := by
    have h := (w314397 (w245451 p K a hΔ) (p * w355979 a N)).mul w106157
    have e : p * (w355979 a N * δ + v989661 a N) = p * w355979 a N * δ + p * v989661 a N := by ring
    rw [e]
    exact h
  obtain ⟨c, hc, w351557⟩ := w206190 K (w231367 a p) _ _ _ _ w480907 hPe w703215
  refine ⟨proj p (w519127 p K) (w519127 p K w579066) w579066 (Q ^ w355979 a N), c 0, c 1, c 2, w106157, w000881, ?_, (w351557 0).1, (w351557 1).1,
    (w351557 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end w439130.D
