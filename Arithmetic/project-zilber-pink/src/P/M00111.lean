module
public import P.M44174

@[expose] public section

noncomputable section
namespace w439130.V.v748001
open Polynomial

variable {S : Type} [CommRing S]

theorem w551158 {N : ℕ} (Θ : Fin N → S) (ϑ u : S) (i : Fin N) :
    (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u * (ϑ - Θ i) = (∏ j, (X - C (Θ j))).eval ϑ * u := by
  rw [eval_prod, ← Finset.mul_prod_erase Finset.univ (fun j => eval ϑ (X - C (Θ j))) (Finset.mem_univ i)]
  simp only [eval_sub, eval_X, eval_C]
  ring

theorem w427165 {ι : Type} (s : Finset ι) (Θ : ι → S) (ϑ : S) :
    (∏ i ∈ s, (X - C (Θ i))).comp (X + C ϑ) = ∏ i ∈ s, (C (ϑ - Θ i) + X) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, mul_comp, ih, sub_comp, X_comp, C_comp, C_sub]
    ring

theorem w250599 (a : S[X]) (M : ℕ) (ha : a.natDegree ≤ M) (ϑ θ e η : S)
    (he : e * (ϑ - θ) = η) :
    e ^ M * a.eval θ = ∑ j : Fin (M + 1), (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * e ^ (M - j) := by
  have h1 : a.eval θ = (taylor ϑ a).eval (θ - ϑ) := by rw [taylor_eval, sub_add_cancel]
  rw [h1, eval_eq_sum_range' (show (taylor ϑ a).natDegree < M + 1 by rw [natDegree_taylor]; omega),
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
  rw [taylor_coeff, ← he, show -(e * (ϑ - θ)) = e * (θ - ϑ) by ring, mul_pow,
    show e ^ M = e ^ (M - j) * e ^ (j : ℕ) by rw [← pow_add, Nat.sub_add_cancel hj]]
  ring

theorem w442619 {N : ℕ} [IsDomain S] (Θ : Fin N → S) (ϑ u η : S) (ε : Fin N → S)
    (hη : (∏ i, (X - C (Θ i))).eval ϑ * u = η) (hε : ∀ i, ε i * (ϑ - Θ i) = η) (h0 : η ≠ 0) (j : ℕ)
    (hj : j < N) :
    (∏ i, (X - C (ε i))).coeff j =
      (-1) ^ (N - j) * (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ * η ^ (N - j - 1) * u := by
  have w448513 : (∏ i, (X - C (Θ i))).eval ϑ = ∏ i, (ϑ - Θ i) := by simp [eval_prod]
  rw [w448513] at hη
  have w547309 : (∏ i, (ϑ - Θ i)) ≠ 0 := by
    rintro h
    exact h0 (by rw [← hη, h, zero_mul])
  have w728137 : C (∏ i, (ϑ - Θ i)) * ∏ i, (X - C (ε i)) = ∏ i, (C (ϑ - Θ i) * X + C (-η)) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hε i, C_neg, C_mul]
    ring
  have w593734 : (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      (∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A, (ϑ - Θ i) else 0) *
        (-η) ^ (N - j) := by
    rw [← coeff_C_mul, w728137, Finset.prod_add, finsetSum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← map_prod C (fun i => ϑ - Θ i) A, ← C_pow, mul_right_comm, ← C_mul, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    split_ifs with h <;> simp [h]
  have w362322 : (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ =
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A, (ϑ - Θ i) else 0 := by
    rw [← taylor_coeff, taylor_apply, w427165, Finset.prod_add, finsetSum_coeff]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hA : A.card ≤ N := by simpa using A.card_le_univ
    rw [Finset.prod_const, ← map_prod C (fun i => ϑ - Θ i) A, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
  obtain ⟨s, h1, h2⟩ : ∃ s : S, (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j = s * (-η) ^ (N - j) ∧
      (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ = s := ⟨_, w593734, w362322⟩
  apply mul_left_cancel₀ w547309
  obtain ⟨m, hm⟩ : ∃ m, N - j = m + 1 := ⟨N - j - 1, by omega⟩
  rw [h1, h2, show N - j - 1 = m by omega, hm, neg_pow η]
  linear_combination (-(-1 : S) ^ (m + 1) * s * η ^ m) * hη

theorem v523684 : v413340 := by
  intro S _ _ N Θ ϑ u W η ε _ h0
  have h1 : ∀ i, ε i * (ϑ - Θ i) = η := fun i => w551158 Θ ϑ u i
  exact ⟨h1, fun j hj => w442619 Θ ϑ u η ε rfl h1 h0 j hj,
    fun M a i ha => w250599 a M ha ϑ (Θ i) (ε i) η (h1 i)⟩

end w439130.V.v748001
