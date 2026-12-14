module
public import P.M15964

public section

namespace w439130.w611278.v100749

variable {ι : Type*} [LinearOrder ι]

private lemma w608025 {J : Finset ι} {j : ι} (hj : j ∈ J) (k : ι) :
    ((J.erase j).filter (· < k)).card + (if j < k then 1 else 0) = (J.filter (· < k)).card := by
  rw [Finset.filter_erase]
  split_ifs with h
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hj, h⟩)
  · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]

private lemma v633756 {J : Finset ι} {j k : ι} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k) :
    (-1 : ℤ) ^ (J.filter (· < j)).card * (-1) ^ ((J.erase j).filter (· < k)).card =
      -((-1) ^ (J.filter (· < k)).card * (-1) ^ ((J.erase k).filter (· < j)).card) := by
  rw [← w608025 hk j, ← w608025 hj k]
  rcases hjk.lt_or_gt with h | h <;> simp [h, h.not_gt, pow_add] <;> ring

theorem w147988 : w246979 := by
  intro ι _ M _ c
  funext J
  simp only [w103277, Finset.smul_sum, smul_smul, Pi.zero_apply]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ hx
    obtain ⟨hj, hkj, hk⟩ : j ∈ J ∧ k ≠ j ∧ k ∈ J := by simpa using hx
    dsimp only
    rw [v633756 hj hk hkj.symm, neg_smul, Finset.erase_right_comm, neg_add_cancel]
  · rintro ⟨j, k⟩ hx _ h
    obtain ⟨-, hkj, -⟩ : j ∈ J ∧ k ≠ j ∧ k ∈ J := by simpa using hx
    exact hkj (congrArg Sigma.fst h)
  · rintro ⟨j, k⟩ hx
    obtain ⟨hj, hkj, hk⟩ : j ∈ J ∧ k ≠ j ∧ k ∈ J := by simpa using hx
    simpa using ⟨hk, hkj.symm, hj⟩
  · intro _ _
    rfl

end w439130.w611278.v100749
