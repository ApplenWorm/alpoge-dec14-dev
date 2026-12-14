import Mathlib

section

noncomputable section

namespace w403962.w862444

open _root_.Polynomial

variable {S : Type} [CommRing S]

theorem w551158 {N : ℕ} (Θ : Fin N → S) (ϑ u : S) (i : Fin N) :
    (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u * (ϑ - Θ i) = (∏ j, (X - C (Θ j))).eval ϑ * u := by
  rw [eval_prod, ← Finset.mul_prod_erase _ (fun j => eval ϑ (X - C (Θ j))) (Finset.mem_univ i)]
  simp only [eval_sub, eval_X, eval_C]
  ring

theorem w427165 {ι : Type} (s : Finset ι) (Θ : ι → S) (ϑ : S) :
    (∏ i ∈ s, (X - C (Θ i))).comp (X + C ϑ) = ∏ i ∈ s, (C (ϑ - Θ i) + X) := by
  rw [prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sub_comp, X_comp, C_comp, C_sub]
  ring

theorem w250599 (a : S[X]) (M : ℕ) (ha : a.natDegree ≤ M) (ϑ θ e η : S)
    (he : e * (ϑ - θ) = η) :
    e ^ M * a.eval θ = ∑ j : Fin (M + 1),
        (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * e ^ (M - j) := by
  have w795580 : (taylor ϑ a).natDegree < M + 1 := by rw [natDegree_taylor]; omega
  rw [show θ = θ - ϑ + ϑ by ring, ← taylor_eval, eval_eq_sum_range' w795580, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_coeff, ← he, show -(e * (ϑ - θ)) = e * (θ - ϑ) by ring, mul_pow,
    ← pow_mul_pow_sub e (Nat.lt_succ_iff.1 j.2)]
  ring

theorem w442619 {N : ℕ} [IsDomain S] (Θ : Fin N → S) (ϑ u η : S)
    (ε : Fin N → S) (hη : (∏ i, (X - C (Θ i))).eval ϑ * u = η) (hε : ∀ i, ε i * (ϑ - Θ i) = η)
    (h0 : η ≠ 0) (j : ℕ) (hj : j < N) :
    (∏ i, (X - C (ε i))).coeff j =
      (-1) ^ (N - j) * (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ * η ^ (N - j - 1) * u := by
  have hW : (∏ i, (X - C (Θ i))).eval ϑ = ∏ i, (ϑ - Θ i) := by simp [eval_prod]
  rw [hW] at hη
  have w547309 : ∏ i, (ϑ - Θ i) ≠ 0 := fun h => h0 (by rw [← hη, h, zero_mul])
  set s := ∑ A ∈ (Finset.univ : Finset (Fin N)).powerset,
    if j = A.card then ∏ i ∈ A, (ϑ - Θ i) else 0
  have w728137 : C (∏ i, (ϑ - Θ i)) * ∏ i, (X - C (ε i)) = ∏ i, (C (ϑ - Θ i) * X + C (-η)) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hε i, C_neg, C_mul]
    ring
  have hcoeff : (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j = s * (-η) ^ (N - j) := by
    rw [← coeff_C_mul, w728137, Finset.prod_add, finsetSum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, ← map_prod C, ← C_pow,
      mul_right_comm, ← C_mul, coeff_C_mul_X_pow, ← Finset.compl_eq_univ_sdiff,
      Finset.card_compl, Fintype.card_fin]
    split_ifs with h <;> simp [h]
  have hderiv : (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ = s := by
    rw [← taylor_coeff, taylor_apply, w427165, Finset.prod_add, finsetSum_coeff]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hA : A.card ≤ N := by simpa using A.card_le_univ
    rw [Finset.prod_const, ← map_prod C, coeff_C_mul_X_pow, ← Finset.compl_eq_univ_sdiff,
      Finset.card_compl, Fintype.card_fin]
    exact if_congr (by omega) rfl rfl
  apply mul_left_cancel₀ w547309
  obtain ⟨m, hm⟩ : ∃ m, N - j = m + 1 := ⟨N - j - 1, by omega⟩
  rw [hcoeff, hderiv, show N - j - 1 = m by omega, hm, neg_pow η]
  linear_combination (-(-1 : S) ^ (m + 1) * s * η ^ m) * hη

theorem w091820 [IsDomain S] {N : ℕ} (Θ : Fin N → S) (ϑ u : S) :
    let W := ∏ i, (X - C (Θ i))
    let η := W.eval ϑ * u
    let ε := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
    u * (derivative W).eval ϑ = 1 → η ≠ 0 → (∀ i, ε i * (ϑ - Θ i) = η) ∧
      (∀ j < N, (∏ i, (X - C (ε i))).coeff j =
        (-1) ^ (N - j) * (hasseDeriv (N - j) W).eval ϑ * η ^ (N - j - 1) * u) ∧
      ∀ (M : ℕ) (a : S[X]) (i : Fin N), a.natDegree ≤ M →
        ε i ^ M * a.eval (Θ i) =
          ∑ j : Fin (M + 1), (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * ε i ^ (M - j) := by
  intro W η ε _ h0
  have hε : ∀ i, ε i * (ϑ - Θ i) = η := w551158 Θ ϑ u
  exact ⟨hε, fun j hj => w442619 Θ ϑ u η ε rfl hε h0 j hj,
    fun M a i ha => w250599 a M ha ϑ (Θ i) (ε i) η (hε i)⟩

theorem w190169 {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (w512847 : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have hZ' : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← w512847 j, Units.inv_mul_cancel_left]
  simp_rw [hZ', mul_assoc, ← Finset.mul_sum, ← hA]
  ring

theorem w112467 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {N : ℕ}
    (ε : Fin N → A) (j : ℕ) :
    f ((∏ i, (X - C (ε i))).coeff j) = (∏ i, (X - C (f (ε i)))).coeff j := by
  rw [← coeff_map]
  simp [Polynomial.map_prod]

theorem w930146 {N : ℕ} (j : ℕ) (hj : j ≤ N) :
    (∏ i : Fin N, (X - C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j =
      (-1) ^ (N - j) * MvPolynomial.esymm (Fin N) ℤ (N - j) := by
  have h := Multiset.prod_X_sub_C_coeff
    (Finset.univ.val.map (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ)) (k := j)
    (by simpa using hj)
  simp only [Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin] at h
  rw [MvPolynomial.esymm_eq_multiset_esymm, ← h]
  rfl

theorem w148878 (m : ℕ) (j : Fin (m + 1)) :
    ((X - C 1) * X ^ m : S[X]).coeff j = if (j : ℕ) + 1 = m + 1 then -1 else 0 := by
  rw [sub_mul, coeff_sub, ← pow_succ', coeff_X_pow, coeff_C_mul, coeff_X_pow]
  have := j.isLt
  split_ifs <;> first | omega | ring

end w403962.w862444
