module
public import P.M17961

public section

namespace w439130.w611278.v100749

variable {ι B κ : Type*} [Fintype ι] [LinearOrder ι] [CommRing B]

private lemma w198748 (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → w529999 ι B)
    (K : Finset ι) (l : κ) (a : ι → ℤ) :
    (w732006 vertex c K l).coeff a = if vertex a ∈ K then 0 else
      (-1 : ℤ) ^ (K.filter (· < vertex a)).card • (c (insert (vertex a) K) l).coeff a :=
  rfl

omit [Fintype ι] in
private lemma w638665 (c : Finset ι → κ → w529999 ι B) (J : Finset ι) (l : κ)
    (a : ι → ℤ) :
    (w103277 c J l).coeff a =
      ∑ j ∈ J, (-1 : ℤ) ^ (J.filter (· < j)).card • (c (J.erase j) l).coeff a := by
  simp only [w103277, Finset.sum_apply, Pi.smul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]

omit [Fintype ι] in
private lemma w784554 {J : Finset ι} {j v : ι} (hj : j ∈ J) (w573381 : v ∉ J) :
    (-1 : ℤ) ^ (J.filter (· < v)).card * (-1) ^ ((insert v J).filter (· < j)).card =
      -((-1) ^ (J.filter (· < j)).card * (-1) ^ ((J.erase j).filter (· < v)).card) := by
  have w173450 : j ≠ v := fun h => w573381 (h ▸ hj)
  have w627888 : ((insert v J).filter (· < j)).card =
      (J.filter (· < j)).card + if v < j then 1 else 0 := by
    rw [Finset.filter_insert]
    split_ifs
    · exact Finset.card_insert_of_notMem (by simp [w573381])
    · rfl
  have w295906 : ((J.erase j).filter (· < v)).card + (if j < v then 1 else 0) =
      (J.filter (· < v)).card := by
    rw [Finset.filter_erase]
    split_ifs with h
    · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hj, h⟩)
    · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]
  rw [w627888, ← w295906]
  rcases w173450.lt_or_gt with h | h <;> simp [h, h.not_gt, pow_add] <;> ring

theorem w669821 : w594807 := by
  intro ι B κ _ _ _ vertex c
  funext J l
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun a => ?_)
  simp only [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, w638665,
    w198748]
  by_cases w573381 : vertex a ∈ J
  · rw [ite_eq_left w573381, add_zero, Finset.sum_eq_single_of_mem _ w573381]
    · rw [ite_eq_right (Finset.notMem_erase _ _), Finset.insert_erase w573381, Finset.filter_erase,
        Finset.erase_eq_of_notMem (by simp), smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
        one_smul]
    · intro j _ w173450
      rw [ite_eq_left (Finset.mem_erase.2 ⟨Ne.symm w173450, w573381⟩), smul_zero]
  · rw [ite_eq_right w573381, Finset.sum_insert w573381, Finset.erase_insert w573381, Finset.filter_insert,
      ite_eq_right (lt_irrefl _), smul_add, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩,
      one_smul, Finset.smul_sum, add_left_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero,
      add_zero]
    intro j hj
    have w173450 : vertex a ≠ j := fun h => w573381 (h ▸ hj)
    rw [ite_eq_right fun h => w573381 (Finset.mem_of_mem_erase h), Finset.erase_insert_of_ne w173450,
      smul_smul, smul_smul, w784554 hj w573381, neg_smul, add_neg_cancel]

end w439130.w611278.v100749
