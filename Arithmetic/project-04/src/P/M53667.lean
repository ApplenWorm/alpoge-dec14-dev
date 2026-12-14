import P.M16617

noncomputable section

namespace w439130.w705092.v746865

open NumberField Height Module Polynomial

namespace w395032

theorem w804594 {K : Type} [Field K] {d : ℕ} (α : Fin d → K) (i : Fin d) :
    eval (α i) (derivative (∏ j, (X - C (α j)))) = ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro b _ hb
    rw [eval_mul, eval_prod,
      Finset.prod_eq_zero (i := i) (Finset.mem_erase.2 ⟨Ne.symm hb, Finset.mem_univ _⟩)]
    · simp
    · simp
  · simp

theorem w321771 {K : Type} [Field K] {d : ℕ} (α : Fin d → K) :
    resultant (∏ j, (X - C (α j))) (derivative (∏ j, (X - C (α j)))) d (d - 1) =
      ∏ i, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  have w795580 : (∏ j, (X - C (α j))).natDegree = d := by simp
  have hle : (derivative (∏ j, (X - C (α j)))).natDegree ≤ d - 1 :=
    (natDegree_derivative_le _).trans (by rw [w795580])
  have h := resultant_prod_left Finset.univ (fun j => X - C (α j))
    (derivative (∏ j, (X - C (α j)))) (d - 1) (by simp [leadingCoeff_X_sub_C]) hle
  rw [w795580] at h
  rw [h]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hle, w804594]

theorem w708379 {K : Type} [Field K] {d : ℕ} (α : Fin d → K) :
    ∏ i, ∏ j ∈ Finset.univ.erase i, (α i - α j) =
      (-1) ^ (d * (d - 1) / 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2 := by
  classical
  have hsplit : ∀ i : Fin d, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
    intro i; ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
      Finset.mem_Ioi]
    exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin d, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i =>
    Finset.disjoint_left.2 fun j h1 h2 => by
      simp only [Finset.mem_Iio, Finset.mem_Ioi] at h1 h2; exact lt_asymm h1 h2
  have h1 : ∏ i : Fin d, ∏ j ∈ Finset.Iio i, (α i - α j) =
      ∏ i : Fin d, ((-1) ^ (i : ℕ) * ∏ j ∈ Finset.Iio i, (α j - α i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Fin.card_Iio i, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by ring
  have h2 : ∏ i : Fin d, ∏ j ∈ Finset.Iio i, (α j - α i) =
      ∏ j : Fin d, ∏ i ∈ Finset.Ioi j, (α j - α i) :=
    Finset.prod_comm' (fun i j => by simp)
  have h3 : ∏ i : Fin d, (-1 : K) ^ (i : ℕ) = (-1) ^ (d * (d - 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i => i) d,
      ← Finset.sum_range_id_mul_two d, Nat.mul_div_cancel _ two_pos]
  calc ∏ i, ∏ j ∈ Finset.univ.erase i, (α i - α j)
      = ∏ i, ((∏ j ∈ Finset.Iio i, (α i - α j)) * ∏ j ∈ Finset.Ioi i, (α i - α j)) :=
        Finset.prod_congr rfl fun i _ => by rw [hsplit, Finset.prod_union (hdisj i)]
    _ = _ := by
        rw [Finset.prod_mul_distrib, h1, Finset.prod_mul_distrib, h3, h2]
        simp only [Finset.prod_pow]
        ring

end w395032

theorem w395032 : w056826 := by
  intro R K _ _ _ _ _ f d α hf hroots
  classical
  have hinj : Function.Injective (algebraMap R K) := FaithfulSMul.algebraMap_injective R K
  have ha : algebraMap R K f.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 (leadingCoeff_ne_zero.2 hf)
  have hPdeg : (∏ j, (X - C (α j))).natDegree = d := by simp
  have w795580 : f.natDegree = d := by
    rw [← natDegree_map_eq_of_injective hinj f, hroots, natDegree_C_mul ha, hPdeg]
  refine ⟨w795580, ?_⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    rw [eq_C_of_natDegree_eq_zero w795580, discr_C]
    simp
  have hpos : 0 < f.degree := natDegree_pos_iff_degree_pos.1 (w795580 ▸ hd)
  have key := congrArg (algebraMap R K) (resultant_deriv hpos)
  rw [← resultant_map_map, ← derivative_map, hroots, derivative_C_mul, w795580,
    resultant_C_mul_left, resultant_C_mul_right, w395032.w321771,
    w395032.w708379] at key
  simp only [map_mul, map_pow, map_neg, map_one] at key
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd.ne'
  have he : 2 * (e + 1) - 2 = e + e := by omega
  rw [Nat.add_sub_cancel] at key
  rw [he]
  have hs : ((-1 : K) ^ ((e + 1) * e / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ (mul_ne_zero hs ha)
  rw [← key]
  ring

end w439130.w705092.v746865
